"""Separate 2304 cover restricted only to a last chord wider than a right angle."""
import lastinside as li
from lastinside import *
def small(box,turn,spec):
    return span_angle(box[1],box[2],turns(turn)[1])[1]<=RIGHT
def read(f):
    li.outside=small
    install_globe()
    run(K,f,False,restricted(None),start=initial(K))
if __name__=='__main__':
    op,name=sys.argv[1:]
    if op!='replay':raise ValueError('operation')
    with open(name,encoding='ascii',newline='') as f:read(f)
