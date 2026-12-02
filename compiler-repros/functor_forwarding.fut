module Builder (_X:{}) = {
  module Build (_Y:{}) = {
    def select (x:i64)=x
  }
}
module Library : {
  module Make: {} -> {module Build: {} -> {val select:i64 -> i64}}
} = {
  module Make (E:{}) = Builder E
}
module A=Library.Make {}
module B=A.Build {}
entry main (x:i64)=B.select x
