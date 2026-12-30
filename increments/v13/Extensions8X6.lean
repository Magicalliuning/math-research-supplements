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

theorem not8_84 (h : pending) : reject t8_84 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t9_84) ![0,8,1,2,3,4,5,6,7] (by decide +kernel) (not9_84 h)
  · exact transfer (q:=t9_177) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (not9_177 h)
  · exact transfer (q:=t9_226) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (not9_226 h)
  · exact transfer (q:=t9_197) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (not9_197 h)
  · exact transfer (q:=t9_205) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (not9_205 h)
  · exact transfer (q:=t9_208) ![0,1,2,3,4,5,8,6,7] (by decide +kernel) (not9_208 h)
  · exact transfer (q:=t9_209) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_209 h)
  · exact transfer (q:=t9_210) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_210 h)

theorem not8_85 (h : pending) : reject t8_85 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t9_85) ![0,8,1,2,3,4,5,6,7] (by decide +kernel) (not9_85 h)
  · exact transfer (q:=t9_179) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (not9_179 h)
  · exact transfer (q:=t9_227) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (not9_227 h)
  · exact transfer (q:=t9_228) ![0,4,5,6,7,1,2,3,8] (by decide +kernel) (not9_228 h)
  · exact transfer (q:=t9_186) ![0,4,8,5,6,7,1,2,3] (by decide +kernel) (not9_186 h)
  · exact transfer (q:=t9_212) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_212 h)
  · exact transfer (q:=t9_213) ![0,1,2,3,4,5,7,6,8] (by decide +kernel) (not9_213 h)
  · exact transfer (q:=t9_213) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_213 h)

theorem not8_86 (h : pending) : reject t8_86 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t9_86) ![0,8,1,2,3,4,5,6,7] (by decide +kernel) (not9_86 h)
  · exact transfer (q:=t9_180) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (not9_180 h)
  · exact transfer (q:=t9_228) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (not9_228 h)
  · exact transfer (q:=t9_255) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (not9_255 h)
  · exact transfer (q:=t9_198) ![0,4,8,5,6,7,1,2,3] (by decide +kernel) (not9_198 h)
  · exact transfer (q:=t9_213) ![0,1,2,3,4,5,8,6,7] (by decide +kernel) (not9_213 h)
  · exact transfer (q:=t9_214) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_214 h)
  · exact transfer (q:=t9_215) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_215 h)

theorem not8_87 (h : pending) : reject t8_87 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t9_87) ![0,8,1,2,3,4,5,6,7] (by decide +kernel) (not9_87 h)
  · exact transfer (q:=t9_181) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (not9_181 h)
  · exact transfer (q:=t9_216) ![0,1,4,5,6,7,2,3,8] (by decide +kernel) (not9_216 h)
  · exact transfer (q:=t9_217) ![0,1,4,5,6,7,2,3,8] (by decide +kernel) (not9_217 h)
  · exact transfer (q:=t9_216) ![0,1,2,3,6,7,4,5,8] (by decide +kernel) (not9_216 h)
  · exact transfer (q:=t9_217) ![0,1,2,3,6,7,4,5,8] (by decide +kernel) (not9_217 h)
  · exact transfer (q:=t9_216) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_216 h)
  · exact transfer (q:=t9_217) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_217 h)

theorem not8_88 (h : pending) : reject t8_88 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t9_88) ![0,8,1,2,3,4,5,6,7] (by decide +kernel) (not9_88 h)
  · exact transfer (q:=t9_182) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (not9_182 h)
  · exact transfer (q:=t9_229) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (not9_229 h)
  · exact transfer (q:=t9_233) ![0,1,4,5,6,7,2,3,8] (by decide +kernel) (not9_233 h)
  · exact transfer (q:=t9_218) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_218 h)
  · exact transfer (q:=t9_219) ![0,1,2,3,4,6,7,5,8] (by decide +kernel) (not9_219 h)
  · exact transfer (q:=t9_219) ![0,1,2,3,4,5,7,6,8] (by decide +kernel) (not9_219 h)
  · exact transfer (q:=t9_219) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_219 h)

theorem not8_89 (h : pending) : reject t8_89 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t9_89) ![0,8,1,2,3,4,5,6,7] (by decide +kernel) (not9_89 h)
  · exact transfer (q:=t9_183) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (not9_183 h)
  · exact transfer (q:=t9_230) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (not9_230 h)
  · exact transfer (q:=t9_243) ![0,1,4,5,6,7,2,3,8] (by decide +kernel) (not9_243 h)
  · exact transfer (q:=t9_219) ![0,1,2,3,4,5,8,6,7] (by decide +kernel) (not9_219 h)
  · exact transfer (q:=t9_222) ![0,1,2,3,4,5,8,6,7] (by decide +kernel) (not9_222 h)
  · exact transfer (q:=t9_220) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_220 h)
  · exact transfer (q:=t9_221) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_221 h)

theorem not8_90 (h : pending) : reject t8_90 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t9_90) ![0,8,1,2,3,4,5,6,7] (by decide +kernel) (not9_90 h)
  · exact transfer (q:=t9_184) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (not9_184 h)
  · exact transfer (q:=t9_231) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (not9_231 h)
  · exact transfer (q:=t9_256) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (not9_256 h)
  · exact transfer (q:=t9_220) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (not9_220 h)
  · exact transfer (q:=t9_223) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_223 h)
  · exact transfer (q:=t9_224) ![0,1,2,3,4,5,7,6,8] (by decide +kernel) (not9_224 h)
  · exact transfer (q:=t9_224) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_224 h)

theorem not8_91 (h : pending) : reject t8_91 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t9_91) ![0,8,1,2,3,4,5,6,7] (by decide +kernel) (not9_91 h)
  · exact transfer (q:=t9_185) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (not9_185 h)
  · exact transfer (q:=t9_232) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (not9_232 h)
  · exact transfer (q:=t9_257) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (not9_257 h)
  · exact transfer (q:=t9_221) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (not9_221 h)
  · exact transfer (q:=t9_224) ![0,1,2,3,4,5,8,6,7] (by decide +kernel) (not9_224 h)
  · exact transfer (q:=t9_225) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_225 h)
  · exact transfer (q:=t9_226) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_226 h)

theorem not8_92 (h : pending) : reject t8_92 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t9_92) ![0,8,1,2,3,4,5,6,7] (by decide +kernel) (not9_92 h)
  · exact transfer (q:=t9_187) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (not9_187 h)
  · exact transfer (q:=t9_229) ![0,1,5,6,7,2,3,4,8] (by decide +kernel) (not9_229 h)
  · exact transfer (q:=t9_230) ![0,1,5,6,7,2,4,3,8] (by decide +kernel) (not9_230 h)
  · exact transfer (q:=t9_230) ![0,1,5,6,7,2,3,4,8] (by decide +kernel) (not9_230 h)
  · exact transfer (q:=t9_229) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_229 h)
  · exact transfer (q:=t9_230) ![0,1,2,3,4,5,7,6,8] (by decide +kernel) (not9_230 h)
  · exact transfer (q:=t9_230) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_230 h)

theorem not8_93 (h : pending) : reject t8_93 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t9_93) ![0,8,1,2,3,4,5,6,7] (by decide +kernel) (not9_93 h)
  · exact transfer (q:=t9_188) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (not9_188 h)
  · exact transfer (q:=t9_233) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (not9_233 h)
  · exact transfer (q:=t9_243) ![0,1,2,4,3,8,5,6,7] (by decide +kernel) (not9_243 h)
  · exact transfer (q:=t9_243) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (not9_243 h)
  · exact transfer (q:=t9_230) ![0,1,2,3,4,5,8,6,7] (by decide +kernel) (not9_230 h)
  · exact transfer (q:=t9_231) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_231 h)
  · exact transfer (q:=t9_232) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_232 h)

theorem not8_94 (h : pending) : reject t8_94 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t9_94) ![0,8,1,2,3,4,5,6,7] (by decide +kernel) (not9_94 h)
  · exact transfer (q:=t9_189) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (not9_189 h)
  · exact transfer (q:=t9_234) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_234 h)
  · exact transfer (q:=t9_235) ![0,1,2,4,5,6,7,3,8] (by decide +kernel) (not9_235 h)
  · exact transfer (q:=t9_235) ![0,1,2,3,5,6,7,4,8] (by decide +kernel) (not9_235 h)
  · exact transfer (q:=t9_235) ![0,1,2,3,4,6,7,5,8] (by decide +kernel) (not9_235 h)
  · exact transfer (q:=t9_235) ![0,1,2,3,4,5,7,6,8] (by decide +kernel) (not9_235 h)
  · exact transfer (q:=t9_235) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_235 h)

theorem not8_95 (h : pending) : reject t8_95 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t9_95) ![0,8,1,2,3,4,5,6,7] (by decide +kernel) (not9_95 h)
  · exact transfer (q:=t9_190) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (not9_190 h)
  · exact transfer (q:=t9_235) ![0,1,2,3,4,5,8,6,7] (by decide +kernel) (not9_235 h)
  · exact transfer (q:=t9_238) ![0,1,2,4,5,3,8,6,7] (by decide +kernel) (not9_238 h)
  · exact transfer (q:=t9_238) ![0,1,2,3,5,4,8,6,7] (by decide +kernel) (not9_238 h)
  · exact transfer (q:=t9_238) ![0,1,2,3,4,5,8,6,7] (by decide +kernel) (not9_238 h)
  · exact transfer (q:=t9_236) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_236 h)
  · exact transfer (q:=t9_237) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_237 h)

theorem not8_96 (h : pending) : reject t8_96 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t9_96) ![0,8,1,2,3,4,5,6,7] (by decide +kernel) (not9_96 h)
  · exact transfer (q:=t9_191) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (not9_191 h)
  · exact transfer (q:=t9_236) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (not9_236 h)
  · exact transfer (q:=t9_244) ![0,1,2,4,3,8,5,6,7] (by decide +kernel) (not9_244 h)
  · exact transfer (q:=t9_244) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (not9_244 h)
  · exact transfer (q:=t9_239) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_239 h)
  · exact transfer (q:=t9_240) ![0,1,2,3,4,5,7,6,8] (by decide +kernel) (not9_240 h)
  · exact transfer (q:=t9_240) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_240 h)

theorem not8_97 (h : pending) : reject t8_97 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t9_97) ![0,8,1,2,3,4,5,6,7] (by decide +kernel) (not9_97 h)
  · exact transfer (q:=t9_192) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (not9_192 h)
  · exact transfer (q:=t9_237) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (not9_237 h)
  · exact transfer (q:=t9_245) ![0,1,2,4,3,8,5,6,7] (by decide +kernel) (not9_245 h)
  · exact transfer (q:=t9_245) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (not9_245 h)
  · exact transfer (q:=t9_240) ![0,1,2,3,4,5,8,6,7] (by decide +kernel) (not9_240 h)
  · exact transfer (q:=t9_241) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_241 h)
  · exact transfer (q:=t9_242) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_242 h)

end V13.Registry
