"""Versioned validation boundary for the accepted definition expander."""
from pathlib import Path
import importlib.util,hashlib,math
H=Path(__file__).resolve().parent
p=H/'expand_pu_definition_block_v1.py'
assert hashlib.sha256(p.read_bytes()).hexdigest()=='e2babb3a6b82bc3d8a9a4b6d9d161d302fa3bf5e83ecf64cff26c36fee9a93d8'
s=importlib.util.spec_from_file_location('pu_definition_validated_parent_v1',p);parent=importlib.util.module_from_spec(s);s.loader.exec_module(parent)

def positive_nat(value,name):
 if type(value)is not int or value<=0:raise ValueError(name+' must be a positive integer')
 return value

class ValidatedPUExpander(parent.PUExpander):
 def __init__(self,free_labels,domain_parameter=1,probe=4096,node_cap=25000,depth_cap=128,seconds=3):
  labels=tuple(free_labels)
  for x in labels:positive_nat(x,'free label')
  positive_nat(domain_parameter,'domain parameter');positive_nat(probe,'probe')
  positive_nat(node_cap,'node cap');positive_nat(depth_cap,'depth cap')
  if type(seconds) not in (int,float) or not math.isfinite(seconds) or seconds<=0:raise ValueError('time cap must be positive and finite')
  super().__init__(labels,domain_parameter=domain_parameter,probe=probe,node_cap=node_cap,depth_cap=depth_cap,seconds=seconds)
 def label(self,value):
  positive_nat(value,'object label')
  return super().label(value)
