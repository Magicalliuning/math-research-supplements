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

theorem not8_98 (h : pending) : reject t8_98 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t9_98) ![0,8,1,2,3,4,5,6,7] (by decide +kernel) (not9_98 h)
  · exact transfer (q:=t9_193) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (not9_193 h)
  · exact transfer (q:=t9_238) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (not9_238 h)
  · exact transfer (q:=t9_258) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (not9_258 h)
  · exact transfer (q:=t9_244) ![0,1,2,3,6,7,4,5,8] (by decide +kernel) (not9_244 h)
  · exact transfer (q:=t9_245) ![0,1,2,3,6,7,4,5,8] (by decide +kernel) (not9_245 h)
  · exact transfer (q:=t9_244) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_244 h)
  · exact transfer (q:=t9_245) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_245 h)

theorem not8_99 (h : pending) : reject t8_99 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t9_99) ![0,8,1,2,3,4,5,6,7] (by decide +kernel) (not9_99 h)
  · exact transfer (q:=t9_194) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (not9_194 h)
  · exact transfer (q:=t9_239) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (not9_239 h)
  · exact transfer (q:=t9_259) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (not9_259 h)
  · exact transfer (q:=t9_246) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_246 h)
  · exact transfer (q:=t9_247) ![0,1,2,3,4,6,7,5,8] (by decide +kernel) (not9_247 h)
  · exact transfer (q:=t9_247) ![0,1,2,3,4,5,7,6,8] (by decide +kernel) (not9_247 h)
  · exact transfer (q:=t9_247) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_247 h)

theorem not8_100 (h : pending) : reject t8_100 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t9_100) ![0,8,1,2,3,4,5,6,7] (by decide +kernel) (not9_100 h)
  · exact transfer (q:=t9_195) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (not9_195 h)
  · exact transfer (q:=t9_240) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (not9_240 h)
  · exact transfer (q:=t9_260) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (not9_260 h)
  · exact transfer (q:=t9_247) ![0,1,2,3,4,5,8,6,7] (by decide +kernel) (not9_247 h)
  · exact transfer (q:=t9_250) ![0,1,2,3,4,5,8,6,7] (by decide +kernel) (not9_250 h)
  · exact transfer (q:=t9_248) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_248 h)
  · exact transfer (q:=t9_249) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_249 h)

theorem not8_101 (h : pending) : reject t8_101 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t9_101) ![0,8,1,2,3,4,5,6,7] (by decide +kernel) (not9_101 h)
  · exact transfer (q:=t9_196) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (not9_196 h)
  · exact transfer (q:=t9_241) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (not9_241 h)
  · exact transfer (q:=t9_261) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (not9_261 h)
  · exact transfer (q:=t9_248) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (not9_248 h)
  · exact transfer (q:=t9_251) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_251 h)
  · exact transfer (q:=t9_252) ![0,1,2,3,4,5,7,6,8] (by decide +kernel) (not9_252 h)
  · exact transfer (q:=t9_252) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_252 h)

theorem not8_102 (h : pending) : reject t8_102 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t9_102) ![0,8,1,2,3,4,5,6,7] (by decide +kernel) (not9_102 h)
  · exact transfer (q:=t9_197) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (not9_197 h)
  · exact transfer (q:=t9_242) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (not9_242 h)
  · exact transfer (q:=t9_262) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (not9_262 h)
  · exact transfer (q:=t9_249) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (not9_249 h)
  · exact transfer (q:=t9_252) ![0,1,2,3,4,5,8,6,7] (by decide +kernel) (not9_252 h)
  · exact transfer (q:=t9_253) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_253 h)
  · exact transfer (q:=t9_254) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_254 h)

theorem not8_103 (h : pending) : reject t8_103 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t9_103) ![0,8,1,2,3,4,5,6,7] (by decide +kernel) (not9_103 h)
  · exact transfer (q:=t9_199) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (not9_199 h)
  · exact transfer (q:=t9_243) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (not9_243 h)
  · exact transfer (q:=t9_256) ![0,1,5,6,7,2,3,4,8] (by decide +kernel) (not9_256 h)
  · exact transfer (q:=t9_257) ![0,1,5,6,7,2,3,4,8] (by decide +kernel) (not9_257 h)
  · exact transfer (q:=t9_243) ![0,1,5,8,6,7,2,3,4] (by decide +kernel) (not9_243 h)
  · exact transfer (q:=t9_256) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_256 h)
  · exact transfer (q:=t9_257) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_257 h)

theorem not8_104 (h : pending) : reject t8_104 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t9_104) ![0,8,1,2,3,4,5,6,7] (by decide +kernel) (not9_104 h)
  · exact transfer (q:=t9_200) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (not9_200 h)
  · exact transfer (q:=t9_244) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (not9_244 h)
  · exact transfer (q:=t9_263) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (not9_263 h)
  · exact transfer (q:=t9_264) ![0,1,2,5,6,7,3,4,8] (by decide +kernel) (not9_264 h)
  · exact transfer (q:=t9_259) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_259 h)
  · exact transfer (q:=t9_260) ![0,1,2,3,4,5,7,6,8] (by decide +kernel) (not9_260 h)
  · exact transfer (q:=t9_260) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_260 h)

theorem not8_105 (h : pending) : reject t8_105 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t9_105) ![0,8,1,2,3,4,5,6,7] (by decide +kernel) (not9_105 h)
  · exact transfer (q:=t9_201) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (not9_201 h)
  · exact transfer (q:=t9_245) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (not9_245 h)
  · exact transfer (q:=t9_264) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (not9_264 h)
  · exact transfer (q:=t9_274) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (not9_274 h)
  · exact transfer (q:=t9_260) ![0,1,2,3,4,5,8,6,7] (by decide +kernel) (not9_260 h)
  · exact transfer (q:=t9_261) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_261 h)
  · exact transfer (q:=t9_262) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_262 h)

theorem not8_106 (h : pending) : reject t8_106 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t9_106) ![0,8,1,2,3,4,5,6,7] (by decide +kernel) (not9_106 h)
  · exact transfer (q:=t9_202) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (not9_202 h)
  · exact transfer (q:=t9_246) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (not9_246 h)
  · exact transfer (q:=t9_265) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_265 h)
  · exact transfer (q:=t9_266) ![0,1,2,3,5,6,7,4,8] (by decide +kernel) (not9_266 h)
  · exact transfer (q:=t9_266) ![0,1,2,3,4,6,7,5,8] (by decide +kernel) (not9_266 h)
  · exact transfer (q:=t9_266) ![0,1,2,3,4,5,7,6,8] (by decide +kernel) (not9_266 h)
  · exact transfer (q:=t9_266) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_266 h)

theorem not8_107 (h : pending) : reject t8_107 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t9_107) ![0,8,1,2,3,4,5,6,7] (by decide +kernel) (not9_107 h)
  · exact transfer (q:=t9_203) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (not9_203 h)
  · exact transfer (q:=t9_247) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (not9_247 h)
  · exact transfer (q:=t9_266) ![0,1,2,3,4,5,8,6,7] (by decide +kernel) (not9_266 h)
  · exact transfer (q:=t9_269) ![0,1,2,3,5,4,8,6,7] (by decide +kernel) (not9_269 h)
  · exact transfer (q:=t9_269) ![0,1,2,3,4,5,8,6,7] (by decide +kernel) (not9_269 h)
  · exact transfer (q:=t9_267) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_267 h)
  · exact transfer (q:=t9_268) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_268 h)

theorem not8_108 (h : pending) : reject t8_108 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t9_108) ![0,8,1,2,3,4,5,6,7] (by decide +kernel) (not9_108 h)
  · exact transfer (q:=t9_204) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (not9_204 h)
  · exact transfer (q:=t9_248) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (not9_248 h)
  · exact transfer (q:=t9_267) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (not9_267 h)
  · exact transfer (q:=t9_275) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (not9_275 h)
  · exact transfer (q:=t9_270) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_270 h)
  · exact transfer (q:=t9_271) ![0,1,2,3,4,5,7,6,8] (by decide +kernel) (not9_271 h)
  · exact transfer (q:=t9_271) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_271 h)

theorem not8_109 (h : pending) : reject t8_109 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t9_109) ![0,8,1,2,3,4,5,6,7] (by decide +kernel) (not9_109 h)
  · exact transfer (q:=t9_205) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (not9_205 h)
  · exact transfer (q:=t9_249) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (not9_249 h)
  · exact transfer (q:=t9_268) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (not9_268 h)
  · exact transfer (q:=t9_276) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (not9_276 h)
  · exact transfer (q:=t9_271) ![0,1,2,3,4,5,8,6,7] (by decide +kernel) (not9_271 h)
  · exact transfer (q:=t9_272) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_272 h)
  · exact transfer (q:=t9_273) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_273 h)

theorem not8_110 (h : pending) : reject t8_110 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t9_110) ![0,8,1,2,3,4,5,6,7] (by decide +kernel) (not9_110 h)
  · exact transfer (q:=t9_206) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (not9_206 h)
  · exact transfer (q:=t9_250) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (not9_250 h)
  · exact transfer (q:=t9_269) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (not9_269 h)
  · exact transfer (q:=t9_275) ![0,1,2,3,6,7,4,5,8] (by decide +kernel) (not9_275 h)
  · exact transfer (q:=t9_276) ![0,1,2,3,6,7,4,5,8] (by decide +kernel) (not9_276 h)
  · exact transfer (q:=t9_275) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_275 h)
  · exact transfer (q:=t9_276) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_276 h)

theorem not8_111 (h : pending) : reject t8_111 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t9_111) ![0,8,1,2,3,4,5,6,7] (by decide +kernel) (not9_111 h)
  · exact transfer (q:=t9_207) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (not9_207 h)
  · exact transfer (q:=t9_251) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (not9_251 h)
  · exact transfer (q:=t9_270) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (not9_270 h)
  · exact transfer (q:=t9_277) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_277 h)
  · exact transfer (q:=t9_278) ![0,1,2,3,4,6,7,5,8] (by decide +kernel) (not9_278 h)
  · exact transfer (q:=t9_278) ![0,1,2,3,4,5,7,6,8] (by decide +kernel) (not9_278 h)
  · exact transfer (q:=t9_278) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_278 h)

end V13.Registry
