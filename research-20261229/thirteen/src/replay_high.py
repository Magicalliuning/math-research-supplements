"""Combine a two-dimensional terminal check and an independent large-angle cover."""
from replay_low import low
from replay_clean33 import clean_rule
from replay_minimal import read
def high_rule(name):
    if name=='high40':
        (plan,band,keep),cls,ext=clean_rule('clean33')
        return (plan,(0,40,180),keep),cls,ext
    raise ValueError('unknown angular range')
if __name__=='__main__':
    low('low40')
    read('high40',*high_rule('high40'))
