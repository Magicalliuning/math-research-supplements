import TenTips0
import TenTips1
import TenTips2
import TenTips3
import TenTips4
import TenTips5
import TenTips6
import TenTips7
import TenTips8
import TenTips9
import TenTips10

namespace V13.BranchTen
open Registry (I Word)
set_option maxHeartbeats 2500000
set_option maxRecDepth 9000

theorem no9_81 (h : pending) : Family.reject 9 Registry.t9_81 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_81) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_81 h)
  · exact Family.transfer (q:=t10_319) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_319 h)
  · exact Family.transfer (q:=t10_174) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_174 h)
  · exact Family.transfer (q:=t10_223) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_223 h)
  · exact Family.transfer (q:=t10_194) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_194 h)
  · exact Family.transfer (q:=t10_202) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_202 h)
  · exact Family.transfer (q:=t10_203) ![0,1,2,3,4,5,7,8,6,9] (by decide +kernel) (no10_203 h)
  · exact Family.transfer (q:=t10_203) ![0,1,2,3,4,5,6,8,7,9] (by decide +kernel) (no10_203 h)
  · exact Family.transfer (q:=t10_203) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_203 h)

theorem no9_82 (h : pending) : Family.reject 9 Registry.t9_82 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_82) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_82 h)
  · exact Family.transfer (q:=t10_320) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_320 h)
  · exact Family.transfer (q:=t10_175) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_175 h)
  · exact Family.transfer (q:=t10_224) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_224 h)
  · exact Family.transfer (q:=t10_195) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_195 h)
  · exact Family.transfer (q:=t10_203) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_203 h)
  · exact Family.transfer (q:=t10_206) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_206 h)
  · exact Family.transfer (q:=t10_204) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_204 h)
  · exact Family.transfer (q:=t10_205) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_205 h)

theorem no9_83 (h : pending) : Family.reject 9 Registry.t9_83 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_83) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_83 h)
  · exact Family.transfer (q:=t10_321) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_321 h)
  · exact Family.transfer (q:=t10_176) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_176 h)
  · exact Family.transfer (q:=t10_225) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_225 h)
  · exact Family.transfer (q:=t10_196) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_196 h)
  · exact Family.transfer (q:=t10_204) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_204 h)
  · exact Family.transfer (q:=t10_207) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_207 h)
  · exact Family.transfer (q:=t10_208) ![0,1,2,3,4,5,6,8,7,9] (by decide +kernel) (no10_208 h)
  · exact Family.transfer (q:=t10_208) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_208 h)

theorem no9_84 (h : pending) : Family.reject 9 Registry.t9_84 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_84) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_84 h)
  · exact Family.transfer (q:=t10_322) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_322 h)
  · exact Family.transfer (q:=t10_177) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_177 h)
  · exact Family.transfer (q:=t10_226) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_226 h)
  · exact Family.transfer (q:=t10_197) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_197 h)
  · exact Family.transfer (q:=t10_205) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_205 h)
  · exact Family.transfer (q:=t10_208) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_208 h)
  · exact Family.transfer (q:=t10_209) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_209 h)
  · exact Family.transfer (q:=t10_210) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_210 h)

theorem no9_85 (h : pending) : Family.reject 9 Registry.t9_85 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_85) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_85 h)
  · exact Family.transfer (q:=t10_323) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_323 h)
  · exact Family.transfer (q:=t10_179) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_179 h)
  · exact Family.transfer (q:=t10_227) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_227 h)
  · exact Family.transfer (q:=t10_228) ![0,1,5,6,7,8,2,3,4,9] (by decide +kernel) (no10_228 h)
  · exact Family.transfer (q:=t10_186) ![0,1,5,9,6,7,8,2,3,4] (by decide +kernel) (no10_186 h)
  · exact Family.transfer (q:=t10_212) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_212 h)
  · exact Family.transfer (q:=t10_213) ![0,1,2,3,4,5,6,8,7,9] (by decide +kernel) (no10_213 h)
  · exact Family.transfer (q:=t10_213) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_213 h)

theorem no9_86 (h : pending) : Family.reject 9 Registry.t9_86 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_86) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_86 h)
  · exact Family.transfer (q:=t10_324) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_324 h)
  · exact Family.transfer (q:=t10_180) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_180 h)
  · exact Family.transfer (q:=t10_228) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_228 h)
  · exact Family.transfer (q:=t10_255) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_255 h)
  · exact Family.transfer (q:=t10_198) ![0,1,5,9,6,7,8,2,3,4] (by decide +kernel) (no10_198 h)
  · exact Family.transfer (q:=t10_213) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_213 h)
  · exact Family.transfer (q:=t10_214) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_214 h)
  · exact Family.transfer (q:=t10_215) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_215 h)

theorem no9_87 (h : pending) : Family.reject 9 Registry.t9_87 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_87) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_87 h)
  · exact Family.transfer (q:=t10_325) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_325 h)
  · exact Family.transfer (q:=t10_181) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_181 h)
  · exact Family.transfer (q:=t10_216) ![0,1,2,5,6,7,8,3,4,9] (by decide +kernel) (no10_216 h)
  · exact Family.transfer (q:=t10_217) ![0,1,2,5,6,7,8,3,4,9] (by decide +kernel) (no10_217 h)
  · exact Family.transfer (q:=t10_216) ![0,1,2,3,4,7,8,5,6,9] (by decide +kernel) (no10_216 h)
  · exact Family.transfer (q:=t10_217) ![0,1,2,3,4,7,8,5,6,9] (by decide +kernel) (no10_217 h)
  · exact Family.transfer (q:=t10_216) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_216 h)
  · exact Family.transfer (q:=t10_217) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_217 h)

theorem no9_88 (h : pending) : Family.reject 9 Registry.t9_88 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_88) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_88 h)
  · exact Family.transfer (q:=t10_326) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_326 h)
  · exact Family.transfer (q:=t10_182) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_182 h)
  · exact Family.transfer (q:=t10_229) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_229 h)
  · exact Family.transfer (q:=t10_233) ![0,1,2,5,6,7,8,3,4,9] (by decide +kernel) (no10_233 h)
  · exact Family.transfer (q:=t10_218) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_218 h)
  · exact Family.transfer (q:=t10_219) ![0,1,2,3,4,5,7,8,6,9] (by decide +kernel) (no10_219 h)
  · exact Family.transfer (q:=t10_219) ![0,1,2,3,4,5,6,8,7,9] (by decide +kernel) (no10_219 h)
  · exact Family.transfer (q:=t10_219) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_219 h)

theorem no9_89 (h : pending) : Family.reject 9 Registry.t9_89 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_89) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_89 h)
  · exact Family.transfer (q:=t10_327) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_327 h)
  · exact Family.transfer (q:=t10_183) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_183 h)
  · exact Family.transfer (q:=t10_230) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_230 h)
  · exact Family.transfer (q:=t10_243) ![0,1,2,5,6,7,8,3,4,9] (by decide +kernel) (no10_243 h)
  · exact Family.transfer (q:=t10_219) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_219 h)
  · exact Family.transfer (q:=t10_222) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_222 h)
  · exact Family.transfer (q:=t10_220) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_220 h)
  · exact Family.transfer (q:=t10_221) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_221 h)

theorem no9_90 (h : pending) : Family.reject 9 Registry.t9_90 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_90) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_90 h)
  · exact Family.transfer (q:=t10_328) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_328 h)
  · exact Family.transfer (q:=t10_184) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_184 h)
  · exact Family.transfer (q:=t10_231) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_231 h)
  · exact Family.transfer (q:=t10_256) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_256 h)
  · exact Family.transfer (q:=t10_220) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_220 h)
  · exact Family.transfer (q:=t10_223) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_223 h)
  · exact Family.transfer (q:=t10_224) ![0,1,2,3,4,5,6,8,7,9] (by decide +kernel) (no10_224 h)
  · exact Family.transfer (q:=t10_224) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_224 h)

theorem no9_91 (h : pending) : Family.reject 9 Registry.t9_91 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_91) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_91 h)
  · exact Family.transfer (q:=t10_329) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_329 h)
  · exact Family.transfer (q:=t10_185) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_185 h)
  · exact Family.transfer (q:=t10_232) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_232 h)
  · exact Family.transfer (q:=t10_257) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_257 h)
  · exact Family.transfer (q:=t10_221) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_221 h)
  · exact Family.transfer (q:=t10_224) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_224 h)
  · exact Family.transfer (q:=t10_225) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_225 h)
  · exact Family.transfer (q:=t10_226) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_226 h)

theorem no9_92 (h : pending) : Family.reject 9 Registry.t9_92 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_92) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_92 h)
  · exact Family.transfer (q:=t10_330) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_330 h)
  · exact Family.transfer (q:=t10_187) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_187 h)
  · exact Family.transfer (q:=t10_229) ![0,1,2,6,7,8,3,4,5,9] (by decide +kernel) (no10_229 h)
  · exact Family.transfer (q:=t10_230) ![0,1,2,6,7,8,3,5,4,9] (by decide +kernel) (no10_230 h)
  · exact Family.transfer (q:=t10_230) ![0,1,2,6,7,8,3,4,5,9] (by decide +kernel) (no10_230 h)
  · exact Family.transfer (q:=t10_229) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_229 h)
  · exact Family.transfer (q:=t10_230) ![0,1,2,3,4,5,6,8,7,9] (by decide +kernel) (no10_230 h)
  · exact Family.transfer (q:=t10_230) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_230 h)

theorem no9_93 (h : pending) : Family.reject 9 Registry.t9_93 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_93) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_93 h)
  · exact Family.transfer (q:=t10_331) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_331 h)
  · exact Family.transfer (q:=t10_188) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_188 h)
  · exact Family.transfer (q:=t10_233) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_233 h)
  · exact Family.transfer (q:=t10_243) ![0,1,2,3,5,4,9,6,7,8] (by decide +kernel) (no10_243 h)
  · exact Family.transfer (q:=t10_243) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_243 h)
  · exact Family.transfer (q:=t10_230) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_230 h)
  · exact Family.transfer (q:=t10_231) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_231 h)
  · exact Family.transfer (q:=t10_232) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_232 h)

theorem no9_94 (h : pending) : Family.reject 9 Registry.t9_94 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_94) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_94 h)
  · exact Family.transfer (q:=t10_332) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_332 h)
  · exact Family.transfer (q:=t10_189) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_189 h)
  · exact Family.transfer (q:=t10_234) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_234 h)
  · exact Family.transfer (q:=t10_235) ![0,1,2,3,5,6,7,8,4,9] (by decide +kernel) (no10_235 h)
  · exact Family.transfer (q:=t10_235) ![0,1,2,3,4,6,7,8,5,9] (by decide +kernel) (no10_235 h)
  · exact Family.transfer (q:=t10_235) ![0,1,2,3,4,5,7,8,6,9] (by decide +kernel) (no10_235 h)
  · exact Family.transfer (q:=t10_235) ![0,1,2,3,4,5,6,8,7,9] (by decide +kernel) (no10_235 h)
  · exact Family.transfer (q:=t10_235) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_235 h)

theorem no9_95 (h : pending) : Family.reject 9 Registry.t9_95 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_95) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_95 h)
  · exact Family.transfer (q:=t10_333) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_333 h)
  · exact Family.transfer (q:=t10_190) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_190 h)
  · exact Family.transfer (q:=t10_235) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_235 h)
  · exact Family.transfer (q:=t10_238) ![0,1,2,3,5,6,4,9,7,8] (by decide +kernel) (no10_238 h)
  · exact Family.transfer (q:=t10_238) ![0,1,2,3,4,6,5,9,7,8] (by decide +kernel) (no10_238 h)
  · exact Family.transfer (q:=t10_238) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_238 h)
  · exact Family.transfer (q:=t10_236) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_236 h)
  · exact Family.transfer (q:=t10_237) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_237 h)

theorem no9_96 (h : pending) : Family.reject 9 Registry.t9_96 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_96) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_96 h)
  · exact Family.transfer (q:=t10_334) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_334 h)
  · exact Family.transfer (q:=t10_191) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_191 h)
  · exact Family.transfer (q:=t10_236) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_236 h)
  · exact Family.transfer (q:=t10_244) ![0,1,2,3,5,4,9,6,7,8] (by decide +kernel) (no10_244 h)
  · exact Family.transfer (q:=t10_244) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_244 h)
  · exact Family.transfer (q:=t10_239) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_239 h)
  · exact Family.transfer (q:=t10_240) ![0,1,2,3,4,5,6,8,7,9] (by decide +kernel) (no10_240 h)
  · exact Family.transfer (q:=t10_240) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_240 h)

theorem no9_97 (h : pending) : Family.reject 9 Registry.t9_97 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_97) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_97 h)
  · exact Family.transfer (q:=t10_335) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_335 h)
  · exact Family.transfer (q:=t10_192) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_192 h)
  · exact Family.transfer (q:=t10_237) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_237 h)
  · exact Family.transfer (q:=t10_245) ![0,1,2,3,5,4,9,6,7,8] (by decide +kernel) (no10_245 h)
  · exact Family.transfer (q:=t10_245) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_245 h)
  · exact Family.transfer (q:=t10_240) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_240 h)
  · exact Family.transfer (q:=t10_241) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_241 h)
  · exact Family.transfer (q:=t10_242) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_242 h)

theorem no9_98 (h : pending) : Family.reject 9 Registry.t9_98 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_98) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_98 h)
  · exact Family.transfer (q:=t10_336) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_336 h)
  · exact Family.transfer (q:=t10_193) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_193 h)
  · exact Family.transfer (q:=t10_238) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_238 h)
  · exact Family.transfer (q:=t10_258) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_258 h)
  · exact Family.transfer (q:=t10_244) ![0,1,2,3,4,7,8,5,6,9] (by decide +kernel) (no10_244 h)
  · exact Family.transfer (q:=t10_245) ![0,1,2,3,4,7,8,5,6,9] (by decide +kernel) (no10_245 h)
  · exact Family.transfer (q:=t10_244) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_244 h)
  · exact Family.transfer (q:=t10_245) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_245 h)

theorem no9_99 (h : pending) : Family.reject 9 Registry.t9_99 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_99) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_99 h)
  · exact Family.transfer (q:=t10_337) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_337 h)
  · exact Family.transfer (q:=t10_194) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_194 h)
  · exact Family.transfer (q:=t10_239) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_239 h)
  · exact Family.transfer (q:=t10_259) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_259 h)
  · exact Family.transfer (q:=t10_246) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_246 h)
  · exact Family.transfer (q:=t10_247) ![0,1,2,3,4,5,7,8,6,9] (by decide +kernel) (no10_247 h)
  · exact Family.transfer (q:=t10_247) ![0,1,2,3,4,5,6,8,7,9] (by decide +kernel) (no10_247 h)
  · exact Family.transfer (q:=t10_247) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_247 h)

theorem no9_100 (h : pending) : Family.reject 9 Registry.t9_100 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_100) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_100 h)
  · exact Family.transfer (q:=t10_338) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_338 h)
  · exact Family.transfer (q:=t10_195) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_195 h)
  · exact Family.transfer (q:=t10_240) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_240 h)
  · exact Family.transfer (q:=t10_260) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_260 h)
  · exact Family.transfer (q:=t10_247) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_247 h)
  · exact Family.transfer (q:=t10_250) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_250 h)
  · exact Family.transfer (q:=t10_248) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_248 h)
  · exact Family.transfer (q:=t10_249) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_249 h)

theorem no9_101 (h : pending) : Family.reject 9 Registry.t9_101 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_101) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_101 h)
  · exact Family.transfer (q:=t10_339) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_339 h)
  · exact Family.transfer (q:=t10_196) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_196 h)
  · exact Family.transfer (q:=t10_241) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_241 h)
  · exact Family.transfer (q:=t10_261) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_261 h)
  · exact Family.transfer (q:=t10_248) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_248 h)
  · exact Family.transfer (q:=t10_251) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_251 h)
  · exact Family.transfer (q:=t10_252) ![0,1,2,3,4,5,6,8,7,9] (by decide +kernel) (no10_252 h)
  · exact Family.transfer (q:=t10_252) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_252 h)

theorem no9_102 (h : pending) : Family.reject 9 Registry.t9_102 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_102) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_102 h)
  · exact Family.transfer (q:=t10_340) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_340 h)
  · exact Family.transfer (q:=t10_197) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_197 h)
  · exact Family.transfer (q:=t10_242) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_242 h)
  · exact Family.transfer (q:=t10_262) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_262 h)
  · exact Family.transfer (q:=t10_249) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_249 h)
  · exact Family.transfer (q:=t10_252) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_252 h)
  · exact Family.transfer (q:=t10_253) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_253 h)
  · exact Family.transfer (q:=t10_254) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_254 h)

theorem no9_103 (h : pending) : Family.reject 9 Registry.t9_103 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_103) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_103 h)
  · exact Family.transfer (q:=t10_341) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_341 h)
  · exact Family.transfer (q:=t10_199) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_199 h)
  · exact Family.transfer (q:=t10_243) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_243 h)
  · exact Family.transfer (q:=t10_256) ![0,1,2,6,7,8,3,4,5,9] (by decide +kernel) (no10_256 h)
  · exact Family.transfer (q:=t10_257) ![0,1,2,6,7,8,3,4,5,9] (by decide +kernel) (no10_257 h)
  · exact Family.transfer (q:=t10_243) ![0,1,2,6,9,7,8,3,4,5] (by decide +kernel) (no10_243 h)
  · exact Family.transfer (q:=t10_256) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_256 h)
  · exact Family.transfer (q:=t10_257) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_257 h)

theorem no9_104 (h : pending) : Family.reject 9 Registry.t9_104 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_104) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_104 h)
  · exact Family.transfer (q:=t10_342) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_342 h)
  · exact Family.transfer (q:=t10_200) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_200 h)
  · exact Family.transfer (q:=t10_244) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_244 h)
  · exact Family.transfer (q:=t10_263) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_263 h)
  · exact Family.transfer (q:=t10_264) ![0,1,2,3,6,7,8,4,5,9] (by decide +kernel) (no10_264 h)
  · exact Family.transfer (q:=t10_259) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_259 h)
  · exact Family.transfer (q:=t10_260) ![0,1,2,3,4,5,6,8,7,9] (by decide +kernel) (no10_260 h)
  · exact Family.transfer (q:=t10_260) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_260 h)

theorem no9_105 (h : pending) : Family.reject 9 Registry.t9_105 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_105) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_105 h)
  · exact Family.transfer (q:=t10_343) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_343 h)
  · exact Family.transfer (q:=t10_201) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_201 h)
  · exact Family.transfer (q:=t10_245) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_245 h)
  · exact Family.transfer (q:=t10_264) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_264 h)
  · exact Family.transfer (q:=t10_274) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_274 h)
  · exact Family.transfer (q:=t10_260) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_260 h)
  · exact Family.transfer (q:=t10_261) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_261 h)
  · exact Family.transfer (q:=t10_262) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_262 h)

theorem no9_106 (h : pending) : Family.reject 9 Registry.t9_106 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_106) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_106 h)
  · exact Family.transfer (q:=t10_344) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_344 h)
  · exact Family.transfer (q:=t10_202) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_202 h)
  · exact Family.transfer (q:=t10_246) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_246 h)
  · exact Family.transfer (q:=t10_265) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_265 h)
  · exact Family.transfer (q:=t10_266) ![0,1,2,3,4,6,7,8,5,9] (by decide +kernel) (no10_266 h)
  · exact Family.transfer (q:=t10_266) ![0,1,2,3,4,5,7,8,6,9] (by decide +kernel) (no10_266 h)
  · exact Family.transfer (q:=t10_266) ![0,1,2,3,4,5,6,8,7,9] (by decide +kernel) (no10_266 h)
  · exact Family.transfer (q:=t10_266) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_266 h)

theorem no9_107 (h : pending) : Family.reject 9 Registry.t9_107 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_107) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_107 h)
  · exact Family.transfer (q:=t10_345) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_345 h)
  · exact Family.transfer (q:=t10_203) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_203 h)
  · exact Family.transfer (q:=t10_247) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_247 h)
  · exact Family.transfer (q:=t10_266) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_266 h)
  · exact Family.transfer (q:=t10_269) ![0,1,2,3,4,6,5,9,7,8] (by decide +kernel) (no10_269 h)
  · exact Family.transfer (q:=t10_269) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_269 h)
  · exact Family.transfer (q:=t10_267) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_267 h)
  · exact Family.transfer (q:=t10_268) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_268 h)

end V13.BranchTen
