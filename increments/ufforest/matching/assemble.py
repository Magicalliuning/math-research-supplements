"""Assemble the previously published proofs used by the equivalence."""
def word_source(root):
    def body(f):
        t=(root/(f+'.lean')).read_text()
        return '\n'.join(k for k in t.splitlines() if not k.startswith('import '))+'\n'
    s='''import MainLink

/-! Reuse the forest word, wiring and sign conversions from the earlier
supplements of Liuning Peng with OpenAI Codex (GPT-6). This file is
assembled from the public WordEval, WordGraph, WordCompose, WordSemantics,
WordTrace, PathLink, Bundles, Wires, WireTests, Translate and Attained
proofs. OldIncident supplies the earlier reachability and insertion
theorems. -/

'''
    s+='\n'.join(body(n) for n in ['WordEval','WordGraph','WordCompose','WordSemantics','WordTrace','PathLink','Bundles','Wires'])
    s+=body('WireTests').split('lemma wireSignature')[0].replace('open Four\n','')+'end ForestWords\n'
    s+=body('Translate')
    u=body('Attained')
    s+=u[:u.index('lemma graphReading')]+u[u.index('omit [Fintype V] in\nlemma realSet'):u.index('theorem fromAll')]+'end ForestWords.Four\n'
    return s
