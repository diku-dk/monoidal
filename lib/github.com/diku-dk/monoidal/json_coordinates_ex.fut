-- A supported fragment of a DMI Feature: key-valued strings and a coordinate pair.
-- UUIDs, timestamps, escapes, whitespace, and arbitrary arrays are not supported.
import "monoidal"
import "monoidal_json"
module J=monoidal_json
module Number={open J.number type v=f64}
module N=J.NestingArrays J.quoted_key Number
module Geometry=N.View.Succ {
  type v=(f64,f64)
  def key=J.Key.pack "coordinates"
  def default=(0f64,0f64)
  def get (x:N.leaf):opt v=match x case #Pair p -> #some p case _ -> #none
} (N.View.Succ {
  type v=bool
  def key=J.Key.pack "type"
  def default=false
  def get (x:N.leaf):opt v=match x
    case #Scalar (#some k) -> #some (J.Key.equal k (J.Key.pack "Point"))
    case _ -> #none
} N.View.Zero)
module Inner=N.Views.Single Geometry
module O=N.Outer Inner
module Fields=O.Nested {
  type v=Geometry.v
  def key=J.Key.pack "geometry"
  def default:v=((0f64,0f64),(false,()))
  def get=id
} (O.Scalar {
  type v=bool
  def key=J.Key.pack "type"
  def default=false
  def get (x:N.leaf):opt v=match x
    case #Scalar (#some k) -> #some (J.Key.equal k (J.Key.pack "Feature"))
    case _ -> #none
} O.Zero)
module TupleRecord=O.Make Fields
module Feature=TupleRecord.with_obs {
  type o={longitude:f64,latitude:f64,is_point:bool,is_feature:bool}
  def obs (((longitude,latitude),(is_point,())),(is_feature,())):o=
    {longitude,latitude,is_point,is_feature}
}
entry main (xs:[]u8)=match Feature.obs (reduce Feature.op Feature.ne (map Feature.gen xs))
  case #some r -> (true,r.longitude,r.latitude,r.is_point,r.is_feature)
  case _ -> (false,0f64,0f64,false,false)
-- ==
-- input { "{\"type\":\"Feature\",\"geometry\":{\"type\":\"Point\",\"coordinates\":[11.5098,56.7169]}}" } output { true 11.5098f64 56.7169f64 true true }
