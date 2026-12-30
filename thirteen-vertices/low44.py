"""Replay the complement of the tighter two-step chord window."""
import cord44 as c
from cord44 import *
def invoke(op,name):
    c.LO=35*D
    c.HI=101*D+D//2
    if op not in ('build','replay'):raise ValueError('op')
    with open(name,'w' if op=='build' else 'r',encoding='ascii',newline='') as f:read(op,f)
if __name__=='__main__':invoke(*sys.argv[1:])
