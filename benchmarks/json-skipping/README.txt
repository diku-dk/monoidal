Compare shared parsing and value skipping on the six-field, 100 MB JSON query.

All variants compute sum(score) for id=5. The four aux01..aux04 fields are
unused. separate_int/shared_int validate bounded i64 values; separate_skip/
shared_skip validate JSON integer syntax only; succskip does not validate
these values. All generated data satisfies every contract.

From this directory:
  smlpkg sync
  caffeinate -i python3 generate.py
  caffeinate -i python3 build.py
  caffeinate -i python3 measure.py
  python3 report.py

Generation uses Standard ML compiled with MLKit and pinned sml-json/sml-random.
The runner expects macOS (/usr/bin/time -l), uses one warm-up and five measured
fresh processes per variant/backend, checks outputs, and reports mean/sample
SD for query and process time plus peak RSS. Do not overlap timing with builds
or other heavy work. Large generated files and measurement outputs are ignored.
Environment metadata describes the reported experiment; results are in the PR.
