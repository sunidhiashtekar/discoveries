# Checking model 097 across exchange formats

The original study describes a Boolean model of the Drosophila wing. Sunidhi Ashtekar’s audit checks whether the model’s published logical rules survive conversion between formats. The test compares all 1,024 states and finds 14 effective regulatory edges among the 16 declared in the source graph. This is a result about the model encoding.

[Source model](https://ginsim.github.io/models/2006-drosophila-DV-boundary/) · [Original paper](https://doi.org/10.1016/j.biosystems.2005.10.003) · [Audit submission and maintainer discussion](https://github.com/sybila/biodivine-boolean-models/pull/152)

## Reproduce

Use the pinned version of the audit together with its model files. Run the following from a fresh working directory with Python 3 and Git installed.

```sh
git clone https://github.com/sunidhiashtekar/biodivine-boolean-models.git model-audit
cd model-audit
git checkout --detach 559281eda71c611621d5dfab1c0b84c78032a24e
python3 -m venv .audit-env
.audit-env/bin/python -m pip install biodivine-aeon==1.4.2
.audit-env/bin/python sources/097_DROSOPHILA-WINGS-AP/check_regulations.py
```

The audit prints the effective edges and reports that all update comparisons passed over 1,024 states. The public pull request is open.
