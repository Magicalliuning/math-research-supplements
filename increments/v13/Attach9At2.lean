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

theorem no9_54 (h : pending) : Family.reject 9 Registry.t9_54 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_54) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_54 h)
  · exact Family.transfer (q:=t10_292) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_292 h)
  · exact Family.transfer (q:=t10_147) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_147 h)
  · exact Family.transfer (q:=t10_211) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_211 h)
  · exact Family.transfer (q:=t10_126) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_126 h)
  · exact Family.transfer (q:=t10_132) ![0,1,2,3,4,7,8,5,6,9] (by decide +kernel) (no10_132 h)
  · exact Family.transfer (q:=t10_133) ![0,1,2,3,4,7,8,5,6,9] (by decide +kernel) (no10_133 h)
  · exact Family.transfer (q:=t10_132) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_132 h)
  · exact Family.transfer (q:=t10_133) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_133 h)

theorem no9_55 (h : pending) : Family.reject 9 Registry.t9_55 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_55) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_55 h)
  · exact Family.transfer (q:=t10_293) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_293 h)
  · exact Family.transfer (q:=t10_148) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_148 h)
  · exact Family.transfer (q:=t10_212) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_212 h)
  · exact Family.transfer (q:=t10_127) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_127 h)
  · exact Family.transfer (q:=t10_134) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_134 h)
  · exact Family.transfer (q:=t10_135) ![0,1,2,3,4,5,7,8,6,9] (by decide +kernel) (no10_135 h)
  · exact Family.transfer (q:=t10_135) ![0,1,2,3,4,5,6,8,7,9] (by decide +kernel) (no10_135 h)
  · exact Family.transfer (q:=t10_135) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_135 h)

theorem no9_56 (h : pending) : Family.reject 9 Registry.t9_56 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_56) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_56 h)
  · exact Family.transfer (q:=t10_294) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_294 h)
  · exact Family.transfer (q:=t10_149) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_149 h)
  · exact Family.transfer (q:=t10_213) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_213 h)
  · exact Family.transfer (q:=t10_128) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_128 h)
  · exact Family.transfer (q:=t10_135) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_135 h)
  · exact Family.transfer (q:=t10_138) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_138 h)
  · exact Family.transfer (q:=t10_136) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_136 h)
  · exact Family.transfer (q:=t10_137) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_137 h)

theorem no9_57 (h : pending) : Family.reject 9 Registry.t9_57 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_57) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_57 h)
  · exact Family.transfer (q:=t10_295) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_295 h)
  · exact Family.transfer (q:=t10_150) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_150 h)
  · exact Family.transfer (q:=t10_214) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_214 h)
  · exact Family.transfer (q:=t10_129) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_129 h)
  · exact Family.transfer (q:=t10_136) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_136 h)
  · exact Family.transfer (q:=t10_139) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_139 h)
  · exact Family.transfer (q:=t10_140) ![0,1,2,3,4,5,6,8,7,9] (by decide +kernel) (no10_140 h)
  · exact Family.transfer (q:=t10_140) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_140 h)

theorem no9_58 (h : pending) : Family.reject 9 Registry.t9_58 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_58) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_58 h)
  · exact Family.transfer (q:=t10_296) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_296 h)
  · exact Family.transfer (q:=t10_151) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_151 h)
  · exact Family.transfer (q:=t10_215) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_215 h)
  · exact Family.transfer (q:=t10_130) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_130 h)
  · exact Family.transfer (q:=t10_137) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_137 h)
  · exact Family.transfer (q:=t10_140) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_140 h)
  · exact Family.transfer (q:=t10_141) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_141 h)
  · exact Family.transfer (q:=t10_142) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_142 h)

theorem no9_59 (h : pending) : Family.reject 9 Registry.t9_59 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_59) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_59 h)
  · exact Family.transfer (q:=t10_297) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_297 h)
  · exact Family.transfer (q:=t10_152) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_152 h)
  · exact Family.transfer (q:=t10_153) ![0,1,5,6,7,8,2,4,3,9] (by decide +kernel) (no10_153 h)
  · exact Family.transfer (q:=t10_153) ![0,1,5,6,7,8,2,3,4,9] (by decide +kernel) (no10_153 h)
  · exact Family.transfer (q:=t10_143) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_143 h)
  · exact Family.transfer (q:=t10_144) ![0,1,2,3,4,5,7,8,6,9] (by decide +kernel) (no10_144 h)
  · exact Family.transfer (q:=t10_144) ![0,1,2,3,4,5,6,8,7,9] (by decide +kernel) (no10_144 h)
  · exact Family.transfer (q:=t10_144) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_144 h)

theorem no9_60 (h : pending) : Family.reject 9 Registry.t9_60 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_60) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_60 h)
  · exact Family.transfer (q:=t10_298) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_298 h)
  · exact Family.transfer (q:=t10_153) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_153 h)
  · exact Family.transfer (q:=t10_178) ![0,1,2,4,3,9,5,6,7,8] (by decide +kernel) (no10_178 h)
  · exact Family.transfer (q:=t10_178) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_178 h)
  · exact Family.transfer (q:=t10_144) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_144 h)
  · exact Family.transfer (q:=t10_147) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_147 h)
  · exact Family.transfer (q:=t10_145) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_145 h)
  · exact Family.transfer (q:=t10_146) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_146 h)

theorem no9_61 (h : pending) : Family.reject 9 Registry.t9_61 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_61) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_61 h)
  · exact Family.transfer (q:=t10_299) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_299 h)
  · exact Family.transfer (q:=t10_154) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_154 h)
  · exact Family.transfer (q:=t10_179) ![0,1,2,4,3,9,5,6,7,8] (by decide +kernel) (no10_179 h)
  · exact Family.transfer (q:=t10_179) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_179 h)
  · exact Family.transfer (q:=t10_145) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_145 h)
  · exact Family.transfer (q:=t10_148) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_148 h)
  · exact Family.transfer (q:=t10_149) ![0,1,2,3,4,5,6,8,7,9] (by decide +kernel) (no10_149 h)
  · exact Family.transfer (q:=t10_149) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_149 h)

theorem no9_62 (h : pending) : Family.reject 9 Registry.t9_62 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_62) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_62 h)
  · exact Family.transfer (q:=t10_300) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_300 h)
  · exact Family.transfer (q:=t10_155) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_155 h)
  · exact Family.transfer (q:=t10_180) ![0,1,2,4,3,9,5,6,7,8] (by decide +kernel) (no10_180 h)
  · exact Family.transfer (q:=t10_180) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_180 h)
  · exact Family.transfer (q:=t10_146) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_146 h)
  · exact Family.transfer (q:=t10_149) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_149 h)
  · exact Family.transfer (q:=t10_150) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_150 h)
  · exact Family.transfer (q:=t10_151) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_151 h)

theorem no9_63 (h : pending) : Family.reject 9 Registry.t9_63 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_63) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_63 h)
  · exact Family.transfer (q:=t10_301) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_301 h)
  · exact Family.transfer (q:=t10_156) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_156 h)
  · exact Family.transfer (q:=t10_166) ![0,1,2,4,5,3,9,6,7,8] (by decide +kernel) (no10_166 h)
  · exact Family.transfer (q:=t10_166) ![0,1,2,3,5,4,9,6,7,8] (by decide +kernel) (no10_166 h)
  · exact Family.transfer (q:=t10_166) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_166 h)
  · exact Family.transfer (q:=t10_153) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_153 h)
  · exact Family.transfer (q:=t10_154) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_154 h)
  · exact Family.transfer (q:=t10_155) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_155 h)

theorem no9_64 (h : pending) : Family.reject 9 Registry.t9_64 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_64) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_64 h)
  · exact Family.transfer (q:=t10_302) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_302 h)
  · exact Family.transfer (q:=t10_157) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_157 h)
  · exact Family.transfer (q:=t10_158) ![0,1,2,4,5,6,7,8,3,9] (by decide +kernel) (no10_158 h)
  · exact Family.transfer (q:=t10_158) ![0,1,2,3,5,6,7,8,4,9] (by decide +kernel) (no10_158 h)
  · exact Family.transfer (q:=t10_158) ![0,1,2,3,4,6,7,8,5,9] (by decide +kernel) (no10_158 h)
  · exact Family.transfer (q:=t10_158) ![0,1,2,3,4,5,7,8,6,9] (by decide +kernel) (no10_158 h)
  · exact Family.transfer (q:=t10_158) ![0,1,2,3,4,5,6,8,7,9] (by decide +kernel) (no10_158 h)
  · exact Family.transfer (q:=t10_158) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_158 h)

theorem no9_65 (h : pending) : Family.reject 9 Registry.t9_65 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_65) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_65 h)
  · exact Family.transfer (q:=t10_303) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_303 h)
  · exact Family.transfer (q:=t10_158) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_158 h)
  · exact Family.transfer (q:=t10_161) ![0,1,2,4,5,6,3,9,7,8] (by decide +kernel) (no10_161 h)
  · exact Family.transfer (q:=t10_161) ![0,1,2,3,5,6,4,9,7,8] (by decide +kernel) (no10_161 h)
  · exact Family.transfer (q:=t10_161) ![0,1,2,3,4,6,5,9,7,8] (by decide +kernel) (no10_161 h)
  · exact Family.transfer (q:=t10_161) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_161 h)
  · exact Family.transfer (q:=t10_159) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_159 h)
  · exact Family.transfer (q:=t10_160) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_160 h)

theorem no9_66 (h : pending) : Family.reject 9 Registry.t9_66 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_66) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_66 h)
  · exact Family.transfer (q:=t10_304) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_304 h)
  · exact Family.transfer (q:=t10_159) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_159 h)
  · exact Family.transfer (q:=t10_167) ![0,1,2,4,5,3,9,6,7,8] (by decide +kernel) (no10_167 h)
  · exact Family.transfer (q:=t10_167) ![0,1,2,3,5,4,9,6,7,8] (by decide +kernel) (no10_167 h)
  · exact Family.transfer (q:=t10_167) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_167 h)
  · exact Family.transfer (q:=t10_162) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_162 h)
  · exact Family.transfer (q:=t10_163) ![0,1,2,3,4,5,6,8,7,9] (by decide +kernel) (no10_163 h)
  · exact Family.transfer (q:=t10_163) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_163 h)

theorem no9_67 (h : pending) : Family.reject 9 Registry.t9_67 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_67) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_67 h)
  · exact Family.transfer (q:=t10_305) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_305 h)
  · exact Family.transfer (q:=t10_160) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_160 h)
  · exact Family.transfer (q:=t10_168) ![0,1,2,4,5,3,9,6,7,8] (by decide +kernel) (no10_168 h)
  · exact Family.transfer (q:=t10_168) ![0,1,2,3,5,4,9,6,7,8] (by decide +kernel) (no10_168 h)
  · exact Family.transfer (q:=t10_168) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_168 h)
  · exact Family.transfer (q:=t10_163) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_163 h)
  · exact Family.transfer (q:=t10_164) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_164 h)
  · exact Family.transfer (q:=t10_165) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_165 h)

theorem no9_68 (h : pending) : Family.reject 9 Registry.t9_68 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_68) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_68 h)
  · exact Family.transfer (q:=t10_306) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_306 h)
  · exact Family.transfer (q:=t10_161) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_161 h)
  · exact Family.transfer (q:=t10_181) ![0,1,2,4,3,9,5,6,7,8] (by decide +kernel) (no10_181 h)
  · exact Family.transfer (q:=t10_181) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_181 h)
  · exact Family.transfer (q:=t10_167) ![0,1,2,3,4,7,8,5,6,9] (by decide +kernel) (no10_167 h)
  · exact Family.transfer (q:=t10_168) ![0,1,2,3,4,7,8,5,6,9] (by decide +kernel) (no10_168 h)
  · exact Family.transfer (q:=t10_167) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_167 h)
  · exact Family.transfer (q:=t10_168) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_168 h)

theorem no9_69 (h : pending) : Family.reject 9 Registry.t9_69 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_69) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_69 h)
  · exact Family.transfer (q:=t10_307) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_307 h)
  · exact Family.transfer (q:=t10_162) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_162 h)
  · exact Family.transfer (q:=t10_182) ![0,1,2,4,3,9,5,6,7,8] (by decide +kernel) (no10_182 h)
  · exact Family.transfer (q:=t10_182) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_182 h)
  · exact Family.transfer (q:=t10_169) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_169 h)
  · exact Family.transfer (q:=t10_170) ![0,1,2,3,4,5,7,8,6,9] (by decide +kernel) (no10_170 h)
  · exact Family.transfer (q:=t10_170) ![0,1,2,3,4,5,6,8,7,9] (by decide +kernel) (no10_170 h)
  · exact Family.transfer (q:=t10_170) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_170 h)

theorem no9_70 (h : pending) : Family.reject 9 Registry.t9_70 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_70) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_70 h)
  · exact Family.transfer (q:=t10_308) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_308 h)
  · exact Family.transfer (q:=t10_163) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_163 h)
  · exact Family.transfer (q:=t10_183) ![0,1,2,4,3,9,5,6,7,8] (by decide +kernel) (no10_183 h)
  · exact Family.transfer (q:=t10_183) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_183 h)
  · exact Family.transfer (q:=t10_170) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_170 h)
  · exact Family.transfer (q:=t10_173) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_173 h)
  · exact Family.transfer (q:=t10_171) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_171 h)
  · exact Family.transfer (q:=t10_172) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_172 h)

theorem no9_71 (h : pending) : Family.reject 9 Registry.t9_71 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_71) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_71 h)
  · exact Family.transfer (q:=t10_309) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_309 h)
  · exact Family.transfer (q:=t10_164) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_164 h)
  · exact Family.transfer (q:=t10_184) ![0,1,2,4,3,9,5,6,7,8] (by decide +kernel) (no10_184 h)
  · exact Family.transfer (q:=t10_184) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_184 h)
  · exact Family.transfer (q:=t10_171) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_171 h)
  · exact Family.transfer (q:=t10_174) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_174 h)
  · exact Family.transfer (q:=t10_175) ![0,1,2,3,4,5,6,8,7,9] (by decide +kernel) (no10_175 h)
  · exact Family.transfer (q:=t10_175) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_175 h)

theorem no9_72 (h : pending) : Family.reject 9 Registry.t9_72 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_72) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_72 h)
  · exact Family.transfer (q:=t10_310) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_310 h)
  · exact Family.transfer (q:=t10_165) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_165 h)
  · exact Family.transfer (q:=t10_185) ![0,1,2,4,3,9,5,6,7,8] (by decide +kernel) (no10_185 h)
  · exact Family.transfer (q:=t10_185) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_185 h)
  · exact Family.transfer (q:=t10_172) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_172 h)
  · exact Family.transfer (q:=t10_175) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_175 h)
  · exact Family.transfer (q:=t10_176) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_176 h)
  · exact Family.transfer (q:=t10_177) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_177 h)

theorem no9_73 (h : pending) : Family.reject 9 Registry.t9_73 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_73) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_73 h)
  · exact Family.transfer (q:=t10_311) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_311 h)
  · exact Family.transfer (q:=t10_166) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_166 h)
  · exact Family.transfer (q:=t10_211) ![0,1,6,7,8,2,3,9,4,5] (by decide +kernel) (no10_211 h)
  · exact Family.transfer (q:=t10_186) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_186 h)
  · exact Family.transfer (q:=t10_198) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_198 h)
  · exact Family.transfer (q:=t10_178) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_178 h)
  · exact Family.transfer (q:=t10_179) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_179 h)
  · exact Family.transfer (q:=t10_180) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_180 h)

theorem no9_74 (h : pending) : Family.reject 9 Registry.t9_74 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_74) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_74 h)
  · exact Family.transfer (q:=t10_312) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_312 h)
  · exact Family.transfer (q:=t10_167) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_167 h)
  · exact Family.transfer (q:=t10_216) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_216 h)
  · exact Family.transfer (q:=t10_187) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_187 h)
  · exact Family.transfer (q:=t10_188) ![0,1,2,3,6,7,8,4,5,9] (by decide +kernel) (no10_188 h)
  · exact Family.transfer (q:=t10_182) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_182 h)
  · exact Family.transfer (q:=t10_183) ![0,1,2,3,4,5,6,8,7,9] (by decide +kernel) (no10_183 h)
  · exact Family.transfer (q:=t10_183) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_183 h)

theorem no9_75 (h : pending) : Family.reject 9 Registry.t9_75 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_75) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_75 h)
  · exact Family.transfer (q:=t10_313) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_313 h)
  · exact Family.transfer (q:=t10_168) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_168 h)
  · exact Family.transfer (q:=t10_217) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_217 h)
  · exact Family.transfer (q:=t10_188) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_188 h)
  · exact Family.transfer (q:=t10_199) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_199 h)
  · exact Family.transfer (q:=t10_183) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_183 h)
  · exact Family.transfer (q:=t10_184) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_184 h)
  · exact Family.transfer (q:=t10_185) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_185 h)

theorem no9_76 (h : pending) : Family.reject 9 Registry.t9_76 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_76) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_76 h)
  · exact Family.transfer (q:=t10_314) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_314 h)
  · exact Family.transfer (q:=t10_169) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_169 h)
  · exact Family.transfer (q:=t10_218) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_218 h)
  · exact Family.transfer (q:=t10_189) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_189 h)
  · exact Family.transfer (q:=t10_190) ![0,1,2,3,4,6,7,8,5,9] (by decide +kernel) (no10_190 h)
  · exact Family.transfer (q:=t10_190) ![0,1,2,3,4,5,7,8,6,9] (by decide +kernel) (no10_190 h)
  · exact Family.transfer (q:=t10_190) ![0,1,2,3,4,5,6,8,7,9] (by decide +kernel) (no10_190 h)
  · exact Family.transfer (q:=t10_190) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_190 h)

theorem no9_77 (h : pending) : Family.reject 9 Registry.t9_77 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_77) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_77 h)
  · exact Family.transfer (q:=t10_315) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_315 h)
  · exact Family.transfer (q:=t10_170) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_170 h)
  · exact Family.transfer (q:=t10_219) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_219 h)
  · exact Family.transfer (q:=t10_190) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_190 h)
  · exact Family.transfer (q:=t10_193) ![0,1,2,3,4,6,5,9,7,8] (by decide +kernel) (no10_193 h)
  · exact Family.transfer (q:=t10_193) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_193 h)
  · exact Family.transfer (q:=t10_191) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_191 h)
  · exact Family.transfer (q:=t10_192) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_192 h)

theorem no9_78 (h : pending) : Family.reject 9 Registry.t9_78 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_78) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_78 h)
  · exact Family.transfer (q:=t10_316) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_316 h)
  · exact Family.transfer (q:=t10_171) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_171 h)
  · exact Family.transfer (q:=t10_220) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_220 h)
  · exact Family.transfer (q:=t10_191) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_191 h)
  · exact Family.transfer (q:=t10_200) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_200 h)
  · exact Family.transfer (q:=t10_194) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_194 h)
  · exact Family.transfer (q:=t10_195) ![0,1,2,3,4,5,6,8,7,9] (by decide +kernel) (no10_195 h)
  · exact Family.transfer (q:=t10_195) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_195 h)

theorem no9_79 (h : pending) : Family.reject 9 Registry.t9_79 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_79) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_79 h)
  · exact Family.transfer (q:=t10_317) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_317 h)
  · exact Family.transfer (q:=t10_172) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_172 h)
  · exact Family.transfer (q:=t10_221) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_221 h)
  · exact Family.transfer (q:=t10_192) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_192 h)
  · exact Family.transfer (q:=t10_201) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_201 h)
  · exact Family.transfer (q:=t10_195) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_195 h)
  · exact Family.transfer (q:=t10_196) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_196 h)
  · exact Family.transfer (q:=t10_197) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_197 h)

theorem no9_80 (h : pending) : Family.reject 9 Registry.t9_80 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_80) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_80 h)
  · exact Family.transfer (q:=t10_318) ![0,1,9,2,3,4,5,6,7,8] (by decide +kernel) (no10_318 h)
  · exact Family.transfer (q:=t10_173) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_173 h)
  · exact Family.transfer (q:=t10_222) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_222 h)
  · exact Family.transfer (q:=t10_193) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_193 h)
  · exact Family.transfer (q:=t10_200) ![0,1,2,3,4,7,8,5,6,9] (by decide +kernel) (no10_200 h)
  · exact Family.transfer (q:=t10_201) ![0,1,2,3,4,7,8,5,6,9] (by decide +kernel) (no10_201 h)
  · exact Family.transfer (q:=t10_200) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_200 h)
  · exact Family.transfer (q:=t10_201) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_201 h)

end V13.BranchTen
