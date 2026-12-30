"""Validate untrimmed boxes and the precise subset certified by low20."""
from replay_low import low,need,D
from replay_link23 import link23_rule
from replay_minimal import read

def mark(box,op,vals):
    if op=='K':
        need(not vals and box[0][1]<=20*D,'out of domain for low20')
        return None
    return box

def config():
    (plan,band,_),cls,ext=link23_rule('link23')
    return (plan,band,mark),cls,ext

if __name__=='__main__':
    low('low20')
    read('link23r',*config())
