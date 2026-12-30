import Attach9At0
import Attach9At1
import Attach9At2
import Attach9At3
import Attach9At4
import Attach9At5
import Attach9At6
import Attach9At7
import Attach9At8
import Attach9At9
import Attach9At10

namespace V13.BranchTen
open Registry (I Word)
set_option maxHeartbeats 2500000
set_option maxRecDepth 9000

theorem no8_81 (h : pending) : Family.reject 9 Registry.t8_81 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t9_81) ![0,8,1,2,3,4,5,6,7] (by decide +kernel) (no9_81 h)
  · exact Family.transfer (q:=Registry.t9_174) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (no9_174 h)
  · exact Family.transfer (q:=Registry.t9_223) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (no9_223 h)
  · exact Family.transfer (q:=Registry.t9_194) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (no9_194 h)
  · exact Family.transfer (q:=Registry.t9_202) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_202 h)
  · exact Family.transfer (q:=Registry.t9_203) ![0,1,2,3,4,6,7,5,8] (by decide +kernel) (no9_203 h)
  · exact Family.transfer (q:=Registry.t9_203) ![0,1,2,3,4,5,7,6,8] (by decide +kernel) (no9_203 h)
  · exact Family.transfer (q:=Registry.t9_203) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_203 h)

theorem no8_82 (h : pending) : Family.reject 9 Registry.t8_82 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t9_82) ![0,8,1,2,3,4,5,6,7] (by decide +kernel) (no9_82 h)
  · exact Family.transfer (q:=Registry.t9_175) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (no9_175 h)
  · exact Family.transfer (q:=Registry.t9_224) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (no9_224 h)
  · exact Family.transfer (q:=Registry.t9_195) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (no9_195 h)
  · exact Family.transfer (q:=Registry.t9_203) ![0,1,2,3,4,5,8,6,7] (by decide +kernel) (no9_203 h)
  · exact Family.transfer (q:=Registry.t9_206) ![0,1,2,3,4,5,8,6,7] (by decide +kernel) (no9_206 h)
  · exact Family.transfer (q:=Registry.t9_204) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_204 h)
  · exact Family.transfer (q:=Registry.t9_205) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_205 h)

theorem no8_83 (h : pending) : Family.reject 9 Registry.t8_83 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t9_83) ![0,8,1,2,3,4,5,6,7] (by decide +kernel) (no9_83 h)
  · exact Family.transfer (q:=Registry.t9_176) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (no9_176 h)
  · exact Family.transfer (q:=Registry.t9_225) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (no9_225 h)
  · exact Family.transfer (q:=Registry.t9_196) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (no9_196 h)
  · exact Family.transfer (q:=Registry.t9_204) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (no9_204 h)
  · exact Family.transfer (q:=Registry.t9_207) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_207 h)
  · exact Family.transfer (q:=Registry.t9_208) ![0,1,2,3,4,5,7,6,8] (by decide +kernel) (no9_208 h)
  · exact Family.transfer (q:=Registry.t9_208) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_208 h)

theorem no8_84 (h : pending) : Family.reject 9 Registry.t8_84 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t9_84) ![0,8,1,2,3,4,5,6,7] (by decide +kernel) (no9_84 h)
  · exact Family.transfer (q:=Registry.t9_177) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (no9_177 h)
  · exact Family.transfer (q:=Registry.t9_226) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (no9_226 h)
  · exact Family.transfer (q:=Registry.t9_197) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (no9_197 h)
  · exact Family.transfer (q:=Registry.t9_205) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (no9_205 h)
  · exact Family.transfer (q:=Registry.t9_208) ![0,1,2,3,4,5,8,6,7] (by decide +kernel) (no9_208 h)
  · exact Family.transfer (q:=Registry.t9_209) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_209 h)
  · exact Family.transfer (q:=Registry.t9_210) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_210 h)

theorem no8_85 (h : pending) : Family.reject 9 Registry.t8_85 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t9_85) ![0,8,1,2,3,4,5,6,7] (by decide +kernel) (no9_85 h)
  · exact Family.transfer (q:=Registry.t9_179) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (no9_179 h)
  · exact Family.transfer (q:=Registry.t9_227) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (no9_227 h)
  · exact Family.transfer (q:=Registry.t9_228) ![0,4,5,6,7,1,2,3,8] (by decide +kernel) (no9_228 h)
  · exact Family.transfer (q:=Registry.t9_186) ![0,4,8,5,6,7,1,2,3] (by decide +kernel) (no9_186 h)
  · exact Family.transfer (q:=Registry.t9_212) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_212 h)
  · exact Family.transfer (q:=Registry.t9_213) ![0,1,2,3,4,5,7,6,8] (by decide +kernel) (no9_213 h)
  · exact Family.transfer (q:=Registry.t9_213) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_213 h)

theorem no8_86 (h : pending) : Family.reject 9 Registry.t8_86 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t9_86) ![0,8,1,2,3,4,5,6,7] (by decide +kernel) (no9_86 h)
  · exact Family.transfer (q:=Registry.t9_180) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (no9_180 h)
  · exact Family.transfer (q:=Registry.t9_228) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (no9_228 h)
  · exact Family.transfer (q:=Registry.t9_255) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (no9_255 h)
  · exact Family.transfer (q:=Registry.t9_198) ![0,4,8,5,6,7,1,2,3] (by decide +kernel) (no9_198 h)
  · exact Family.transfer (q:=Registry.t9_213) ![0,1,2,3,4,5,8,6,7] (by decide +kernel) (no9_213 h)
  · exact Family.transfer (q:=Registry.t9_214) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_214 h)
  · exact Family.transfer (q:=Registry.t9_215) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_215 h)

theorem no8_87 (h : pending) : Family.reject 9 Registry.t8_87 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t9_87) ![0,8,1,2,3,4,5,6,7] (by decide +kernel) (no9_87 h)
  · exact Family.transfer (q:=Registry.t9_181) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (no9_181 h)
  · exact Family.transfer (q:=Registry.t9_216) ![0,1,4,5,6,7,2,3,8] (by decide +kernel) (no9_216 h)
  · exact Family.transfer (q:=Registry.t9_217) ![0,1,4,5,6,7,2,3,8] (by decide +kernel) (no9_217 h)
  · exact Family.transfer (q:=Registry.t9_216) ![0,1,2,3,6,7,4,5,8] (by decide +kernel) (no9_216 h)
  · exact Family.transfer (q:=Registry.t9_217) ![0,1,2,3,6,7,4,5,8] (by decide +kernel) (no9_217 h)
  · exact Family.transfer (q:=Registry.t9_216) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_216 h)
  · exact Family.transfer (q:=Registry.t9_217) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_217 h)

theorem no8_88 (h : pending) : Family.reject 9 Registry.t8_88 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t9_88) ![0,8,1,2,3,4,5,6,7] (by decide +kernel) (no9_88 h)
  · exact Family.transfer (q:=Registry.t9_182) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (no9_182 h)
  · exact Family.transfer (q:=Registry.t9_229) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (no9_229 h)
  · exact Family.transfer (q:=Registry.t9_233) ![0,1,4,5,6,7,2,3,8] (by decide +kernel) (no9_233 h)
  · exact Family.transfer (q:=Registry.t9_218) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_218 h)
  · exact Family.transfer (q:=Registry.t9_219) ![0,1,2,3,4,6,7,5,8] (by decide +kernel) (no9_219 h)
  · exact Family.transfer (q:=Registry.t9_219) ![0,1,2,3,4,5,7,6,8] (by decide +kernel) (no9_219 h)
  · exact Family.transfer (q:=Registry.t9_219) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_219 h)

theorem no8_89 (h : pending) : Family.reject 9 Registry.t8_89 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t9_89) ![0,8,1,2,3,4,5,6,7] (by decide +kernel) (no9_89 h)
  · exact Family.transfer (q:=Registry.t9_183) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (no9_183 h)
  · exact Family.transfer (q:=Registry.t9_230) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (no9_230 h)
  · exact Family.transfer (q:=Registry.t9_243) ![0,1,4,5,6,7,2,3,8] (by decide +kernel) (no9_243 h)
  · exact Family.transfer (q:=Registry.t9_219) ![0,1,2,3,4,5,8,6,7] (by decide +kernel) (no9_219 h)
  · exact Family.transfer (q:=Registry.t9_222) ![0,1,2,3,4,5,8,6,7] (by decide +kernel) (no9_222 h)
  · exact Family.transfer (q:=Registry.t9_220) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_220 h)
  · exact Family.transfer (q:=Registry.t9_221) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_221 h)

theorem no8_90 (h : pending) : Family.reject 9 Registry.t8_90 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t9_90) ![0,8,1,2,3,4,5,6,7] (by decide +kernel) (no9_90 h)
  · exact Family.transfer (q:=Registry.t9_184) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (no9_184 h)
  · exact Family.transfer (q:=Registry.t9_231) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (no9_231 h)
  · exact Family.transfer (q:=Registry.t9_256) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (no9_256 h)
  · exact Family.transfer (q:=Registry.t9_220) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (no9_220 h)
  · exact Family.transfer (q:=Registry.t9_223) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_223 h)
  · exact Family.transfer (q:=Registry.t9_224) ![0,1,2,3,4,5,7,6,8] (by decide +kernel) (no9_224 h)
  · exact Family.transfer (q:=Registry.t9_224) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_224 h)

theorem no8_91 (h : pending) : Family.reject 9 Registry.t8_91 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t9_91) ![0,8,1,2,3,4,5,6,7] (by decide +kernel) (no9_91 h)
  · exact Family.transfer (q:=Registry.t9_185) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (no9_185 h)
  · exact Family.transfer (q:=Registry.t9_232) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (no9_232 h)
  · exact Family.transfer (q:=Registry.t9_257) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (no9_257 h)
  · exact Family.transfer (q:=Registry.t9_221) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (no9_221 h)
  · exact Family.transfer (q:=Registry.t9_224) ![0,1,2,3,4,5,8,6,7] (by decide +kernel) (no9_224 h)
  · exact Family.transfer (q:=Registry.t9_225) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_225 h)
  · exact Family.transfer (q:=Registry.t9_226) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_226 h)

theorem no8_92 (h : pending) : Family.reject 9 Registry.t8_92 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t9_92) ![0,8,1,2,3,4,5,6,7] (by decide +kernel) (no9_92 h)
  · exact Family.transfer (q:=Registry.t9_187) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (no9_187 h)
  · exact Family.transfer (q:=Registry.t9_229) ![0,1,5,6,7,2,3,4,8] (by decide +kernel) (no9_229 h)
  · exact Family.transfer (q:=Registry.t9_230) ![0,1,5,6,7,2,4,3,8] (by decide +kernel) (no9_230 h)
  · exact Family.transfer (q:=Registry.t9_230) ![0,1,5,6,7,2,3,4,8] (by decide +kernel) (no9_230 h)
  · exact Family.transfer (q:=Registry.t9_229) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_229 h)
  · exact Family.transfer (q:=Registry.t9_230) ![0,1,2,3,4,5,7,6,8] (by decide +kernel) (no9_230 h)
  · exact Family.transfer (q:=Registry.t9_230) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_230 h)

theorem no8_93 (h : pending) : Family.reject 9 Registry.t8_93 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t9_93) ![0,8,1,2,3,4,5,6,7] (by decide +kernel) (no9_93 h)
  · exact Family.transfer (q:=Registry.t9_188) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (no9_188 h)
  · exact Family.transfer (q:=Registry.t9_233) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (no9_233 h)
  · exact Family.transfer (q:=Registry.t9_243) ![0,1,2,4,3,8,5,6,7] (by decide +kernel) (no9_243 h)
  · exact Family.transfer (q:=Registry.t9_243) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (no9_243 h)
  · exact Family.transfer (q:=Registry.t9_230) ![0,1,2,3,4,5,8,6,7] (by decide +kernel) (no9_230 h)
  · exact Family.transfer (q:=Registry.t9_231) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_231 h)
  · exact Family.transfer (q:=Registry.t9_232) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_232 h)

theorem no8_94 (h : pending) : Family.reject 9 Registry.t8_94 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t9_94) ![0,8,1,2,3,4,5,6,7] (by decide +kernel) (no9_94 h)
  · exact Family.transfer (q:=Registry.t9_189) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (no9_189 h)
  · exact Family.transfer (q:=Registry.t9_234) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_234 h)
  · exact Family.transfer (q:=Registry.t9_235) ![0,1,2,4,5,6,7,3,8] (by decide +kernel) (no9_235 h)
  · exact Family.transfer (q:=Registry.t9_235) ![0,1,2,3,5,6,7,4,8] (by decide +kernel) (no9_235 h)
  · exact Family.transfer (q:=Registry.t9_235) ![0,1,2,3,4,6,7,5,8] (by decide +kernel) (no9_235 h)
  · exact Family.transfer (q:=Registry.t9_235) ![0,1,2,3,4,5,7,6,8] (by decide +kernel) (no9_235 h)
  · exact Family.transfer (q:=Registry.t9_235) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_235 h)

theorem no8_95 (h : pending) : Family.reject 9 Registry.t8_95 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t9_95) ![0,8,1,2,3,4,5,6,7] (by decide +kernel) (no9_95 h)
  · exact Family.transfer (q:=Registry.t9_190) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (no9_190 h)
  · exact Family.transfer (q:=Registry.t9_235) ![0,1,2,3,4,5,8,6,7] (by decide +kernel) (no9_235 h)
  · exact Family.transfer (q:=Registry.t9_238) ![0,1,2,4,5,3,8,6,7] (by decide +kernel) (no9_238 h)
  · exact Family.transfer (q:=Registry.t9_238) ![0,1,2,3,5,4,8,6,7] (by decide +kernel) (no9_238 h)
  · exact Family.transfer (q:=Registry.t9_238) ![0,1,2,3,4,5,8,6,7] (by decide +kernel) (no9_238 h)
  · exact Family.transfer (q:=Registry.t9_236) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_236 h)
  · exact Family.transfer (q:=Registry.t9_237) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_237 h)

theorem no8_96 (h : pending) : Family.reject 9 Registry.t8_96 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t9_96) ![0,8,1,2,3,4,5,6,7] (by decide +kernel) (no9_96 h)
  · exact Family.transfer (q:=Registry.t9_191) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (no9_191 h)
  · exact Family.transfer (q:=Registry.t9_236) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (no9_236 h)
  · exact Family.transfer (q:=Registry.t9_244) ![0,1,2,4,3,8,5,6,7] (by decide +kernel) (no9_244 h)
  · exact Family.transfer (q:=Registry.t9_244) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (no9_244 h)
  · exact Family.transfer (q:=Registry.t9_239) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_239 h)
  · exact Family.transfer (q:=Registry.t9_240) ![0,1,2,3,4,5,7,6,8] (by decide +kernel) (no9_240 h)
  · exact Family.transfer (q:=Registry.t9_240) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_240 h)

theorem no8_97 (h : pending) : Family.reject 9 Registry.t8_97 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t9_97) ![0,8,1,2,3,4,5,6,7] (by decide +kernel) (no9_97 h)
  · exact Family.transfer (q:=Registry.t9_192) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (no9_192 h)
  · exact Family.transfer (q:=Registry.t9_237) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (no9_237 h)
  · exact Family.transfer (q:=Registry.t9_245) ![0,1,2,4,3,8,5,6,7] (by decide +kernel) (no9_245 h)
  · exact Family.transfer (q:=Registry.t9_245) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (no9_245 h)
  · exact Family.transfer (q:=Registry.t9_240) ![0,1,2,3,4,5,8,6,7] (by decide +kernel) (no9_240 h)
  · exact Family.transfer (q:=Registry.t9_241) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_241 h)
  · exact Family.transfer (q:=Registry.t9_242) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_242 h)

theorem no8_98 (h : pending) : Family.reject 9 Registry.t8_98 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t9_98) ![0,8,1,2,3,4,5,6,7] (by decide +kernel) (no9_98 h)
  · exact Family.transfer (q:=Registry.t9_193) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (no9_193 h)
  · exact Family.transfer (q:=Registry.t9_238) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (no9_238 h)
  · exact Family.transfer (q:=Registry.t9_258) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (no9_258 h)
  · exact Family.transfer (q:=Registry.t9_244) ![0,1,2,3,6,7,4,5,8] (by decide +kernel) (no9_244 h)
  · exact Family.transfer (q:=Registry.t9_245) ![0,1,2,3,6,7,4,5,8] (by decide +kernel) (no9_245 h)
  · exact Family.transfer (q:=Registry.t9_244) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_244 h)
  · exact Family.transfer (q:=Registry.t9_245) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_245 h)

theorem no8_99 (h : pending) : Family.reject 9 Registry.t8_99 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t9_99) ![0,8,1,2,3,4,5,6,7] (by decide +kernel) (no9_99 h)
  · exact Family.transfer (q:=Registry.t9_194) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (no9_194 h)
  · exact Family.transfer (q:=Registry.t9_239) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (no9_239 h)
  · exact Family.transfer (q:=Registry.t9_259) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (no9_259 h)
  · exact Family.transfer (q:=Registry.t9_246) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_246 h)
  · exact Family.transfer (q:=Registry.t9_247) ![0,1,2,3,4,6,7,5,8] (by decide +kernel) (no9_247 h)
  · exact Family.transfer (q:=Registry.t9_247) ![0,1,2,3,4,5,7,6,8] (by decide +kernel) (no9_247 h)
  · exact Family.transfer (q:=Registry.t9_247) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_247 h)

theorem no8_100 (h : pending) : Family.reject 9 Registry.t8_100 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t9_100) ![0,8,1,2,3,4,5,6,7] (by decide +kernel) (no9_100 h)
  · exact Family.transfer (q:=Registry.t9_195) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (no9_195 h)
  · exact Family.transfer (q:=Registry.t9_240) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (no9_240 h)
  · exact Family.transfer (q:=Registry.t9_260) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (no9_260 h)
  · exact Family.transfer (q:=Registry.t9_247) ![0,1,2,3,4,5,8,6,7] (by decide +kernel) (no9_247 h)
  · exact Family.transfer (q:=Registry.t9_250) ![0,1,2,3,4,5,8,6,7] (by decide +kernel) (no9_250 h)
  · exact Family.transfer (q:=Registry.t9_248) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_248 h)
  · exact Family.transfer (q:=Registry.t9_249) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_249 h)

theorem no8_101 (h : pending) : Family.reject 9 Registry.t8_101 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t9_101) ![0,8,1,2,3,4,5,6,7] (by decide +kernel) (no9_101 h)
  · exact Family.transfer (q:=Registry.t9_196) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (no9_196 h)
  · exact Family.transfer (q:=Registry.t9_241) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (no9_241 h)
  · exact Family.transfer (q:=Registry.t9_261) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (no9_261 h)
  · exact Family.transfer (q:=Registry.t9_248) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (no9_248 h)
  · exact Family.transfer (q:=Registry.t9_251) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_251 h)
  · exact Family.transfer (q:=Registry.t9_252) ![0,1,2,3,4,5,7,6,8] (by decide +kernel) (no9_252 h)
  · exact Family.transfer (q:=Registry.t9_252) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_252 h)

theorem no8_102 (h : pending) : Family.reject 9 Registry.t8_102 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t9_102) ![0,8,1,2,3,4,5,6,7] (by decide +kernel) (no9_102 h)
  · exact Family.transfer (q:=Registry.t9_197) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (no9_197 h)
  · exact Family.transfer (q:=Registry.t9_242) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (no9_242 h)
  · exact Family.transfer (q:=Registry.t9_262) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (no9_262 h)
  · exact Family.transfer (q:=Registry.t9_249) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (no9_249 h)
  · exact Family.transfer (q:=Registry.t9_252) ![0,1,2,3,4,5,8,6,7] (by decide +kernel) (no9_252 h)
  · exact Family.transfer (q:=Registry.t9_253) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_253 h)
  · exact Family.transfer (q:=Registry.t9_254) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_254 h)

theorem no8_103 (h : pending) : Family.reject 9 Registry.t8_103 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t9_103) ![0,8,1,2,3,4,5,6,7] (by decide +kernel) (no9_103 h)
  · exact Family.transfer (q:=Registry.t9_199) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (no9_199 h)
  · exact Family.transfer (q:=Registry.t9_243) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (no9_243 h)
  · exact Family.transfer (q:=Registry.t9_256) ![0,1,5,6,7,2,3,4,8] (by decide +kernel) (no9_256 h)
  · exact Family.transfer (q:=Registry.t9_257) ![0,1,5,6,7,2,3,4,8] (by decide +kernel) (no9_257 h)
  · exact Family.transfer (q:=Registry.t9_243) ![0,1,5,8,6,7,2,3,4] (by decide +kernel) (no9_243 h)
  · exact Family.transfer (q:=Registry.t9_256) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_256 h)
  · exact Family.transfer (q:=Registry.t9_257) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_257 h)

theorem no8_104 (h : pending) : Family.reject 9 Registry.t8_104 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t9_104) ![0,8,1,2,3,4,5,6,7] (by decide +kernel) (no9_104 h)
  · exact Family.transfer (q:=Registry.t9_200) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (no9_200 h)
  · exact Family.transfer (q:=Registry.t9_244) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (no9_244 h)
  · exact Family.transfer (q:=Registry.t9_263) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (no9_263 h)
  · exact Family.transfer (q:=Registry.t9_264) ![0,1,2,5,6,7,3,4,8] (by decide +kernel) (no9_264 h)
  · exact Family.transfer (q:=Registry.t9_259) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_259 h)
  · exact Family.transfer (q:=Registry.t9_260) ![0,1,2,3,4,5,7,6,8] (by decide +kernel) (no9_260 h)
  · exact Family.transfer (q:=Registry.t9_260) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_260 h)

theorem no8_105 (h : pending) : Family.reject 9 Registry.t8_105 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t9_105) ![0,8,1,2,3,4,5,6,7] (by decide +kernel) (no9_105 h)
  · exact Family.transfer (q:=Registry.t9_201) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (no9_201 h)
  · exact Family.transfer (q:=Registry.t9_245) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (no9_245 h)
  · exact Family.transfer (q:=Registry.t9_264) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (no9_264 h)
  · exact Family.transfer (q:=Registry.t9_274) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (no9_274 h)
  · exact Family.transfer (q:=Registry.t9_260) ![0,1,2,3,4,5,8,6,7] (by decide +kernel) (no9_260 h)
  · exact Family.transfer (q:=Registry.t9_261) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_261 h)
  · exact Family.transfer (q:=Registry.t9_262) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_262 h)

theorem no8_106 (h : pending) : Family.reject 9 Registry.t8_106 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t9_106) ![0,8,1,2,3,4,5,6,7] (by decide +kernel) (no9_106 h)
  · exact Family.transfer (q:=Registry.t9_202) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (no9_202 h)
  · exact Family.transfer (q:=Registry.t9_246) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (no9_246 h)
  · exact Family.transfer (q:=Registry.t9_265) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_265 h)
  · exact Family.transfer (q:=Registry.t9_266) ![0,1,2,3,5,6,7,4,8] (by decide +kernel) (no9_266 h)
  · exact Family.transfer (q:=Registry.t9_266) ![0,1,2,3,4,6,7,5,8] (by decide +kernel) (no9_266 h)
  · exact Family.transfer (q:=Registry.t9_266) ![0,1,2,3,4,5,7,6,8] (by decide +kernel) (no9_266 h)
  · exact Family.transfer (q:=Registry.t9_266) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_266 h)

theorem no8_107 (h : pending) : Family.reject 9 Registry.t8_107 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t9_107) ![0,8,1,2,3,4,5,6,7] (by decide +kernel) (no9_107 h)
  · exact Family.transfer (q:=Registry.t9_203) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (no9_203 h)
  · exact Family.transfer (q:=Registry.t9_247) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (no9_247 h)
  · exact Family.transfer (q:=Registry.t9_266) ![0,1,2,3,4,5,8,6,7] (by decide +kernel) (no9_266 h)
  · exact Family.transfer (q:=Registry.t9_269) ![0,1,2,3,5,4,8,6,7] (by decide +kernel) (no9_269 h)
  · exact Family.transfer (q:=Registry.t9_269) ![0,1,2,3,4,5,8,6,7] (by decide +kernel) (no9_269 h)
  · exact Family.transfer (q:=Registry.t9_267) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_267 h)
  · exact Family.transfer (q:=Registry.t9_268) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_268 h)

end V13.BranchTen
