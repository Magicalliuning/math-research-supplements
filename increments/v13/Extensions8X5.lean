import Terminal0
import Terminal1
import Terminal2
import Terminal3
import Terminal4
import Terminal5
import Terminal6
import Terminal7

namespace V13.Registry

set_option maxHeartbeats 2000000
set_option maxRecDepth 9000

theorem not8_70 (h : pending) : reject t8_70 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t9_70) ![0,8,1,2,3,4,5,6,7] (by decide +kernel) (not9_70 h)
  · exact transfer (q:=t9_163) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (not9_163 h)
  · exact transfer (q:=t9_183) ![0,1,3,2,8,4,5,6,7] (by decide +kernel) (not9_183 h)
  · exact transfer (q:=t9_183) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (not9_183 h)
  · exact transfer (q:=t9_170) ![0,1,2,3,4,5,8,6,7] (by decide +kernel) (not9_170 h)
  · exact transfer (q:=t9_173) ![0,1,2,3,4,5,8,6,7] (by decide +kernel) (not9_173 h)
  · exact transfer (q:=t9_171) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_171 h)
  · exact transfer (q:=t9_172) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_172 h)

theorem not8_71 (h : pending) : reject t8_71 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t9_71) ![0,8,1,2,3,4,5,6,7] (by decide +kernel) (not9_71 h)
  · exact transfer (q:=t9_164) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (not9_164 h)
  · exact transfer (q:=t9_184) ![0,1,3,2,8,4,5,6,7] (by decide +kernel) (not9_184 h)
  · exact transfer (q:=t9_184) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (not9_184 h)
  · exact transfer (q:=t9_171) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (not9_171 h)
  · exact transfer (q:=t9_174) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_174 h)
  · exact transfer (q:=t9_175) ![0,1,2,3,4,5,7,6,8] (by decide +kernel) (not9_175 h)
  · exact transfer (q:=t9_175) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_175 h)

theorem not8_72 (h : pending) : reject t8_72 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t9_72) ![0,8,1,2,3,4,5,6,7] (by decide +kernel) (not9_72 h)
  · exact transfer (q:=t9_165) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (not9_165 h)
  · exact transfer (q:=t9_185) ![0,1,3,2,8,4,5,6,7] (by decide +kernel) (not9_185 h)
  · exact transfer (q:=t9_185) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (not9_185 h)
  · exact transfer (q:=t9_172) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (not9_172 h)
  · exact transfer (q:=t9_175) ![0,1,2,3,4,5,8,6,7] (by decide +kernel) (not9_175 h)
  · exact transfer (q:=t9_176) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_176 h)
  · exact transfer (q:=t9_177) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_177 h)

theorem not8_73 (h : pending) : reject t8_73 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t9_73) ![0,8,1,2,3,4,5,6,7] (by decide +kernel) (not9_73 h)
  · exact transfer (q:=t9_166) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (not9_166 h)
  · exact transfer (q:=t9_211) ![0,5,6,7,1,2,8,3,4] (by decide +kernel) (not9_211 h)
  · exact transfer (q:=t9_186) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (not9_186 h)
  · exact transfer (q:=t9_198) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (not9_198 h)
  · exact transfer (q:=t9_178) ![0,1,2,3,4,5,8,6,7] (by decide +kernel) (not9_178 h)
  · exact transfer (q:=t9_179) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_179 h)
  · exact transfer (q:=t9_180) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_180 h)

theorem not8_74 (h : pending) : reject t8_74 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t9_74) ![0,8,1,2,3,4,5,6,7] (by decide +kernel) (not9_74 h)
  · exact transfer (q:=t9_167) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (not9_167 h)
  · exact transfer (q:=t9_216) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (not9_216 h)
  · exact transfer (q:=t9_187) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (not9_187 h)
  · exact transfer (q:=t9_188) ![0,1,2,5,6,7,3,4,8] (by decide +kernel) (not9_188 h)
  · exact transfer (q:=t9_182) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_182 h)
  · exact transfer (q:=t9_183) ![0,1,2,3,4,5,7,6,8] (by decide +kernel) (not9_183 h)
  · exact transfer (q:=t9_183) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_183 h)

theorem not8_75 (h : pending) : reject t8_75 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t9_75) ![0,8,1,2,3,4,5,6,7] (by decide +kernel) (not9_75 h)
  · exact transfer (q:=t9_168) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (not9_168 h)
  · exact transfer (q:=t9_217) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (not9_217 h)
  · exact transfer (q:=t9_188) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (not9_188 h)
  · exact transfer (q:=t9_199) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (not9_199 h)
  · exact transfer (q:=t9_183) ![0,1,2,3,4,5,8,6,7] (by decide +kernel) (not9_183 h)
  · exact transfer (q:=t9_184) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_184 h)
  · exact transfer (q:=t9_185) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_185 h)

theorem not8_76 (h : pending) : reject t8_76 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t9_76) ![0,8,1,2,3,4,5,6,7] (by decide +kernel) (not9_76 h)
  · exact transfer (q:=t9_169) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (not9_169 h)
  · exact transfer (q:=t9_218) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (not9_218 h)
  · exact transfer (q:=t9_189) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_189 h)
  · exact transfer (q:=t9_190) ![0,1,2,3,5,6,7,4,8] (by decide +kernel) (not9_190 h)
  · exact transfer (q:=t9_190) ![0,1,2,3,4,6,7,5,8] (by decide +kernel) (not9_190 h)
  · exact transfer (q:=t9_190) ![0,1,2,3,4,5,7,6,8] (by decide +kernel) (not9_190 h)
  · exact transfer (q:=t9_190) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_190 h)

theorem not8_77 (h : pending) : reject t8_77 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t9_77) ![0,8,1,2,3,4,5,6,7] (by decide +kernel) (not9_77 h)
  · exact transfer (q:=t9_170) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (not9_170 h)
  · exact transfer (q:=t9_219) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (not9_219 h)
  · exact transfer (q:=t9_190) ![0,1,2,3,4,5,8,6,7] (by decide +kernel) (not9_190 h)
  · exact transfer (q:=t9_193) ![0,1,2,3,5,4,8,6,7] (by decide +kernel) (not9_193 h)
  · exact transfer (q:=t9_193) ![0,1,2,3,4,5,8,6,7] (by decide +kernel) (not9_193 h)
  · exact transfer (q:=t9_191) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_191 h)
  · exact transfer (q:=t9_192) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_192 h)

theorem not8_78 (h : pending) : reject t8_78 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t9_78) ![0,8,1,2,3,4,5,6,7] (by decide +kernel) (not9_78 h)
  · exact transfer (q:=t9_171) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (not9_171 h)
  · exact transfer (q:=t9_220) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (not9_220 h)
  · exact transfer (q:=t9_191) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (not9_191 h)
  · exact transfer (q:=t9_200) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (not9_200 h)
  · exact transfer (q:=t9_194) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_194 h)
  · exact transfer (q:=t9_195) ![0,1,2,3,4,5,7,6,8] (by decide +kernel) (not9_195 h)
  · exact transfer (q:=t9_195) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_195 h)

theorem not8_79 (h : pending) : reject t8_79 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t9_79) ![0,8,1,2,3,4,5,6,7] (by decide +kernel) (not9_79 h)
  · exact transfer (q:=t9_172) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (not9_172 h)
  · exact transfer (q:=t9_221) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (not9_221 h)
  · exact transfer (q:=t9_192) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (not9_192 h)
  · exact transfer (q:=t9_201) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (not9_201 h)
  · exact transfer (q:=t9_195) ![0,1,2,3,4,5,8,6,7] (by decide +kernel) (not9_195 h)
  · exact transfer (q:=t9_196) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_196 h)
  · exact transfer (q:=t9_197) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_197 h)

theorem not8_80 (h : pending) : reject t8_80 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t9_80) ![0,8,1,2,3,4,5,6,7] (by decide +kernel) (not9_80 h)
  · exact transfer (q:=t9_173) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (not9_173 h)
  · exact transfer (q:=t9_222) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (not9_222 h)
  · exact transfer (q:=t9_193) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (not9_193 h)
  · exact transfer (q:=t9_200) ![0,1,2,3,6,7,4,5,8] (by decide +kernel) (not9_200 h)
  · exact transfer (q:=t9_201) ![0,1,2,3,6,7,4,5,8] (by decide +kernel) (not9_201 h)
  · exact transfer (q:=t9_200) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_200 h)
  · exact transfer (q:=t9_201) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_201 h)

theorem not8_81 (h : pending) : reject t8_81 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t9_81) ![0,8,1,2,3,4,5,6,7] (by decide +kernel) (not9_81 h)
  · exact transfer (q:=t9_174) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (not9_174 h)
  · exact transfer (q:=t9_223) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (not9_223 h)
  · exact transfer (q:=t9_194) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (not9_194 h)
  · exact transfer (q:=t9_202) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_202 h)
  · exact transfer (q:=t9_203) ![0,1,2,3,4,6,7,5,8] (by decide +kernel) (not9_203 h)
  · exact transfer (q:=t9_203) ![0,1,2,3,4,5,7,6,8] (by decide +kernel) (not9_203 h)
  · exact transfer (q:=t9_203) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_203 h)

theorem not8_82 (h : pending) : reject t8_82 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t9_82) ![0,8,1,2,3,4,5,6,7] (by decide +kernel) (not9_82 h)
  · exact transfer (q:=t9_175) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (not9_175 h)
  · exact transfer (q:=t9_224) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (not9_224 h)
  · exact transfer (q:=t9_195) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (not9_195 h)
  · exact transfer (q:=t9_203) ![0,1,2,3,4,5,8,6,7] (by decide +kernel) (not9_203 h)
  · exact transfer (q:=t9_206) ![0,1,2,3,4,5,8,6,7] (by decide +kernel) (not9_206 h)
  · exact transfer (q:=t9_204) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_204 h)
  · exact transfer (q:=t9_205) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_205 h)

theorem not8_83 (h : pending) : reject t8_83 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t9_83) ![0,8,1,2,3,4,5,6,7] (by decide +kernel) (not9_83 h)
  · exact transfer (q:=t9_176) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (not9_176 h)
  · exact transfer (q:=t9_225) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (not9_225 h)
  · exact transfer (q:=t9_196) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (not9_196 h)
  · exact transfer (q:=t9_204) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (not9_204 h)
  · exact transfer (q:=t9_207) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_207 h)
  · exact transfer (q:=t9_208) ![0,1,2,3,4,5,7,6,8] (by decide +kernel) (not9_208 h)
  · exact transfer (q:=t9_208) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_208 h)

end V13.Registry
