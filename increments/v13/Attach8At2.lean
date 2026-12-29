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

theorem no8_54 (h : pending) : Family.reject 9 Registry.t8_54 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t9_54) ![0,8,1,2,3,4,5,6,7] (by decide +kernel) (no9_54 h)
  · exact Family.transfer (q:=Registry.t9_147) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (no9_147 h)
  · exact Family.transfer (q:=Registry.t9_211) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (no9_211 h)
  · exact Family.transfer (q:=Registry.t9_126) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (no9_126 h)
  · exact Family.transfer (q:=Registry.t9_132) ![0,1,2,3,6,7,4,5,8] (by decide +kernel) (no9_132 h)
  · exact Family.transfer (q:=Registry.t9_133) ![0,1,2,3,6,7,4,5,8] (by decide +kernel) (no9_133 h)
  · exact Family.transfer (q:=Registry.t9_132) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_132 h)
  · exact Family.transfer (q:=Registry.t9_133) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_133 h)

theorem no8_55 (h : pending) : Family.reject 9 Registry.t8_55 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t9_55) ![0,8,1,2,3,4,5,6,7] (by decide +kernel) (no9_55 h)
  · exact Family.transfer (q:=Registry.t9_148) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (no9_148 h)
  · exact Family.transfer (q:=Registry.t9_212) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (no9_212 h)
  · exact Family.transfer (q:=Registry.t9_127) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (no9_127 h)
  · exact Family.transfer (q:=Registry.t9_134) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_134 h)
  · exact Family.transfer (q:=Registry.t9_135) ![0,1,2,3,4,6,7,5,8] (by decide +kernel) (no9_135 h)
  · exact Family.transfer (q:=Registry.t9_135) ![0,1,2,3,4,5,7,6,8] (by decide +kernel) (no9_135 h)
  · exact Family.transfer (q:=Registry.t9_135) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_135 h)

theorem no8_56 (h : pending) : Family.reject 9 Registry.t8_56 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t9_56) ![0,8,1,2,3,4,5,6,7] (by decide +kernel) (no9_56 h)
  · exact Family.transfer (q:=Registry.t9_149) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (no9_149 h)
  · exact Family.transfer (q:=Registry.t9_213) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (no9_213 h)
  · exact Family.transfer (q:=Registry.t9_128) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (no9_128 h)
  · exact Family.transfer (q:=Registry.t9_135) ![0,1,2,3,4,5,8,6,7] (by decide +kernel) (no9_135 h)
  · exact Family.transfer (q:=Registry.t9_138) ![0,1,2,3,4,5,8,6,7] (by decide +kernel) (no9_138 h)
  · exact Family.transfer (q:=Registry.t9_136) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_136 h)
  · exact Family.transfer (q:=Registry.t9_137) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_137 h)

theorem no8_57 (h : pending) : Family.reject 9 Registry.t8_57 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t9_57) ![0,8,1,2,3,4,5,6,7] (by decide +kernel) (no9_57 h)
  · exact Family.transfer (q:=Registry.t9_150) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (no9_150 h)
  · exact Family.transfer (q:=Registry.t9_214) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (no9_214 h)
  · exact Family.transfer (q:=Registry.t9_129) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (no9_129 h)
  · exact Family.transfer (q:=Registry.t9_136) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (no9_136 h)
  · exact Family.transfer (q:=Registry.t9_139) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_139 h)
  · exact Family.transfer (q:=Registry.t9_140) ![0,1,2,3,4,5,7,6,8] (by decide +kernel) (no9_140 h)
  · exact Family.transfer (q:=Registry.t9_140) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_140 h)

theorem no8_58 (h : pending) : Family.reject 9 Registry.t8_58 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t9_58) ![0,8,1,2,3,4,5,6,7] (by decide +kernel) (no9_58 h)
  · exact Family.transfer (q:=Registry.t9_151) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (no9_151 h)
  · exact Family.transfer (q:=Registry.t9_215) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (no9_215 h)
  · exact Family.transfer (q:=Registry.t9_130) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (no9_130 h)
  · exact Family.transfer (q:=Registry.t9_137) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (no9_137 h)
  · exact Family.transfer (q:=Registry.t9_140) ![0,1,2,3,4,5,8,6,7] (by decide +kernel) (no9_140 h)
  · exact Family.transfer (q:=Registry.t9_141) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_141 h)
  · exact Family.transfer (q:=Registry.t9_142) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_142 h)

theorem no8_59 (h : pending) : Family.reject 9 Registry.t8_59 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t9_59) ![0,8,1,2,3,4,5,6,7] (by decide +kernel) (no9_59 h)
  · exact Family.transfer (q:=Registry.t9_152) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (no9_152 h)
  · exact Family.transfer (q:=Registry.t9_153) ![0,4,5,6,7,1,3,2,8] (by decide +kernel) (no9_153 h)
  · exact Family.transfer (q:=Registry.t9_153) ![0,4,5,6,7,1,2,3,8] (by decide +kernel) (no9_153 h)
  · exact Family.transfer (q:=Registry.t9_143) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_143 h)
  · exact Family.transfer (q:=Registry.t9_144) ![0,1,2,3,4,6,7,5,8] (by decide +kernel) (no9_144 h)
  · exact Family.transfer (q:=Registry.t9_144) ![0,1,2,3,4,5,7,6,8] (by decide +kernel) (no9_144 h)
  · exact Family.transfer (q:=Registry.t9_144) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_144 h)

theorem no8_60 (h : pending) : Family.reject 9 Registry.t8_60 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t9_60) ![0,8,1,2,3,4,5,6,7] (by decide +kernel) (no9_60 h)
  · exact Family.transfer (q:=Registry.t9_153) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (no9_153 h)
  · exact Family.transfer (q:=Registry.t9_178) ![0,1,3,2,8,4,5,6,7] (by decide +kernel) (no9_178 h)
  · exact Family.transfer (q:=Registry.t9_178) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (no9_178 h)
  · exact Family.transfer (q:=Registry.t9_144) ![0,1,2,3,4,5,8,6,7] (by decide +kernel) (no9_144 h)
  · exact Family.transfer (q:=Registry.t9_147) ![0,1,2,3,4,5,8,6,7] (by decide +kernel) (no9_147 h)
  · exact Family.transfer (q:=Registry.t9_145) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_145 h)
  · exact Family.transfer (q:=Registry.t9_146) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_146 h)

theorem no8_61 (h : pending) : Family.reject 9 Registry.t8_61 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t9_61) ![0,8,1,2,3,4,5,6,7] (by decide +kernel) (no9_61 h)
  · exact Family.transfer (q:=Registry.t9_154) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (no9_154 h)
  · exact Family.transfer (q:=Registry.t9_179) ![0,1,3,2,8,4,5,6,7] (by decide +kernel) (no9_179 h)
  · exact Family.transfer (q:=Registry.t9_179) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (no9_179 h)
  · exact Family.transfer (q:=Registry.t9_145) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (no9_145 h)
  · exact Family.transfer (q:=Registry.t9_148) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_148 h)
  · exact Family.transfer (q:=Registry.t9_149) ![0,1,2,3,4,5,7,6,8] (by decide +kernel) (no9_149 h)
  · exact Family.transfer (q:=Registry.t9_149) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_149 h)

theorem no8_62 (h : pending) : Family.reject 9 Registry.t8_62 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t9_62) ![0,8,1,2,3,4,5,6,7] (by decide +kernel) (no9_62 h)
  · exact Family.transfer (q:=Registry.t9_155) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (no9_155 h)
  · exact Family.transfer (q:=Registry.t9_180) ![0,1,3,2,8,4,5,6,7] (by decide +kernel) (no9_180 h)
  · exact Family.transfer (q:=Registry.t9_180) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (no9_180 h)
  · exact Family.transfer (q:=Registry.t9_146) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (no9_146 h)
  · exact Family.transfer (q:=Registry.t9_149) ![0,1,2,3,4,5,8,6,7] (by decide +kernel) (no9_149 h)
  · exact Family.transfer (q:=Registry.t9_150) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_150 h)
  · exact Family.transfer (q:=Registry.t9_151) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_151 h)

theorem no8_63 (h : pending) : Family.reject 9 Registry.t8_63 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t9_63) ![0,8,1,2,3,4,5,6,7] (by decide +kernel) (no9_63 h)
  · exact Family.transfer (q:=Registry.t9_156) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (no9_156 h)
  · exact Family.transfer (q:=Registry.t9_166) ![0,1,3,4,2,8,5,6,7] (by decide +kernel) (no9_166 h)
  · exact Family.transfer (q:=Registry.t9_166) ![0,1,2,4,3,8,5,6,7] (by decide +kernel) (no9_166 h)
  · exact Family.transfer (q:=Registry.t9_166) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (no9_166 h)
  · exact Family.transfer (q:=Registry.t9_153) ![0,1,2,3,4,5,8,6,7] (by decide +kernel) (no9_153 h)
  · exact Family.transfer (q:=Registry.t9_154) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_154 h)
  · exact Family.transfer (q:=Registry.t9_155) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_155 h)

theorem no8_64 (h : pending) : Family.reject 9 Registry.t8_64 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t9_64) ![0,8,1,2,3,4,5,6,7] (by decide +kernel) (no9_64 h)
  · exact Family.transfer (q:=Registry.t9_157) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_157 h)
  · exact Family.transfer (q:=Registry.t9_158) ![0,1,3,4,5,6,7,2,8] (by decide +kernel) (no9_158 h)
  · exact Family.transfer (q:=Registry.t9_158) ![0,1,2,4,5,6,7,3,8] (by decide +kernel) (no9_158 h)
  · exact Family.transfer (q:=Registry.t9_158) ![0,1,2,3,5,6,7,4,8] (by decide +kernel) (no9_158 h)
  · exact Family.transfer (q:=Registry.t9_158) ![0,1,2,3,4,6,7,5,8] (by decide +kernel) (no9_158 h)
  · exact Family.transfer (q:=Registry.t9_158) ![0,1,2,3,4,5,7,6,8] (by decide +kernel) (no9_158 h)
  · exact Family.transfer (q:=Registry.t9_158) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_158 h)

theorem no8_65 (h : pending) : Family.reject 9 Registry.t8_65 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t9_65) ![0,8,1,2,3,4,5,6,7] (by decide +kernel) (no9_65 h)
  · exact Family.transfer (q:=Registry.t9_158) ![0,1,2,3,4,5,8,6,7] (by decide +kernel) (no9_158 h)
  · exact Family.transfer (q:=Registry.t9_161) ![0,1,3,4,5,2,8,6,7] (by decide +kernel) (no9_161 h)
  · exact Family.transfer (q:=Registry.t9_161) ![0,1,2,4,5,3,8,6,7] (by decide +kernel) (no9_161 h)
  · exact Family.transfer (q:=Registry.t9_161) ![0,1,2,3,5,4,8,6,7] (by decide +kernel) (no9_161 h)
  · exact Family.transfer (q:=Registry.t9_161) ![0,1,2,3,4,5,8,6,7] (by decide +kernel) (no9_161 h)
  · exact Family.transfer (q:=Registry.t9_159) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_159 h)
  · exact Family.transfer (q:=Registry.t9_160) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_160 h)

theorem no8_66 (h : pending) : Family.reject 9 Registry.t8_66 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t9_66) ![0,8,1,2,3,4,5,6,7] (by decide +kernel) (no9_66 h)
  · exact Family.transfer (q:=Registry.t9_159) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (no9_159 h)
  · exact Family.transfer (q:=Registry.t9_167) ![0,1,3,4,2,8,5,6,7] (by decide +kernel) (no9_167 h)
  · exact Family.transfer (q:=Registry.t9_167) ![0,1,2,4,3,8,5,6,7] (by decide +kernel) (no9_167 h)
  · exact Family.transfer (q:=Registry.t9_167) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (no9_167 h)
  · exact Family.transfer (q:=Registry.t9_162) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_162 h)
  · exact Family.transfer (q:=Registry.t9_163) ![0,1,2,3,4,5,7,6,8] (by decide +kernel) (no9_163 h)
  · exact Family.transfer (q:=Registry.t9_163) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_163 h)

theorem no8_67 (h : pending) : Family.reject 9 Registry.t8_67 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t9_67) ![0,8,1,2,3,4,5,6,7] (by decide +kernel) (no9_67 h)
  · exact Family.transfer (q:=Registry.t9_160) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (no9_160 h)
  · exact Family.transfer (q:=Registry.t9_168) ![0,1,3,4,2,8,5,6,7] (by decide +kernel) (no9_168 h)
  · exact Family.transfer (q:=Registry.t9_168) ![0,1,2,4,3,8,5,6,7] (by decide +kernel) (no9_168 h)
  · exact Family.transfer (q:=Registry.t9_168) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (no9_168 h)
  · exact Family.transfer (q:=Registry.t9_163) ![0,1,2,3,4,5,8,6,7] (by decide +kernel) (no9_163 h)
  · exact Family.transfer (q:=Registry.t9_164) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_164 h)
  · exact Family.transfer (q:=Registry.t9_165) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_165 h)

theorem no8_68 (h : pending) : Family.reject 9 Registry.t8_68 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t9_68) ![0,8,1,2,3,4,5,6,7] (by decide +kernel) (no9_68 h)
  · exact Family.transfer (q:=Registry.t9_161) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (no9_161 h)
  · exact Family.transfer (q:=Registry.t9_181) ![0,1,3,2,8,4,5,6,7] (by decide +kernel) (no9_181 h)
  · exact Family.transfer (q:=Registry.t9_181) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (no9_181 h)
  · exact Family.transfer (q:=Registry.t9_167) ![0,1,2,3,6,7,4,5,8] (by decide +kernel) (no9_167 h)
  · exact Family.transfer (q:=Registry.t9_168) ![0,1,2,3,6,7,4,5,8] (by decide +kernel) (no9_168 h)
  · exact Family.transfer (q:=Registry.t9_167) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_167 h)
  · exact Family.transfer (q:=Registry.t9_168) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_168 h)

theorem no8_69 (h : pending) : Family.reject 9 Registry.t8_69 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t9_69) ![0,8,1,2,3,4,5,6,7] (by decide +kernel) (no9_69 h)
  · exact Family.transfer (q:=Registry.t9_162) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (no9_162 h)
  · exact Family.transfer (q:=Registry.t9_182) ![0,1,3,2,8,4,5,6,7] (by decide +kernel) (no9_182 h)
  · exact Family.transfer (q:=Registry.t9_182) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (no9_182 h)
  · exact Family.transfer (q:=Registry.t9_169) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_169 h)
  · exact Family.transfer (q:=Registry.t9_170) ![0,1,2,3,4,6,7,5,8] (by decide +kernel) (no9_170 h)
  · exact Family.transfer (q:=Registry.t9_170) ![0,1,2,3,4,5,7,6,8] (by decide +kernel) (no9_170 h)
  · exact Family.transfer (q:=Registry.t9_170) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_170 h)

theorem no8_70 (h : pending) : Family.reject 9 Registry.t8_70 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t9_70) ![0,8,1,2,3,4,5,6,7] (by decide +kernel) (no9_70 h)
  · exact Family.transfer (q:=Registry.t9_163) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (no9_163 h)
  · exact Family.transfer (q:=Registry.t9_183) ![0,1,3,2,8,4,5,6,7] (by decide +kernel) (no9_183 h)
  · exact Family.transfer (q:=Registry.t9_183) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (no9_183 h)
  · exact Family.transfer (q:=Registry.t9_170) ![0,1,2,3,4,5,8,6,7] (by decide +kernel) (no9_170 h)
  · exact Family.transfer (q:=Registry.t9_173) ![0,1,2,3,4,5,8,6,7] (by decide +kernel) (no9_173 h)
  · exact Family.transfer (q:=Registry.t9_171) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_171 h)
  · exact Family.transfer (q:=Registry.t9_172) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_172 h)

theorem no8_71 (h : pending) : Family.reject 9 Registry.t8_71 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t9_71) ![0,8,1,2,3,4,5,6,7] (by decide +kernel) (no9_71 h)
  · exact Family.transfer (q:=Registry.t9_164) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (no9_164 h)
  · exact Family.transfer (q:=Registry.t9_184) ![0,1,3,2,8,4,5,6,7] (by decide +kernel) (no9_184 h)
  · exact Family.transfer (q:=Registry.t9_184) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (no9_184 h)
  · exact Family.transfer (q:=Registry.t9_171) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (no9_171 h)
  · exact Family.transfer (q:=Registry.t9_174) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_174 h)
  · exact Family.transfer (q:=Registry.t9_175) ![0,1,2,3,4,5,7,6,8] (by decide +kernel) (no9_175 h)
  · exact Family.transfer (q:=Registry.t9_175) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_175 h)

theorem no8_72 (h : pending) : Family.reject 9 Registry.t8_72 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t9_72) ![0,8,1,2,3,4,5,6,7] (by decide +kernel) (no9_72 h)
  · exact Family.transfer (q:=Registry.t9_165) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (no9_165 h)
  · exact Family.transfer (q:=Registry.t9_185) ![0,1,3,2,8,4,5,6,7] (by decide +kernel) (no9_185 h)
  · exact Family.transfer (q:=Registry.t9_185) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (no9_185 h)
  · exact Family.transfer (q:=Registry.t9_172) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (no9_172 h)
  · exact Family.transfer (q:=Registry.t9_175) ![0,1,2,3,4,5,8,6,7] (by decide +kernel) (no9_175 h)
  · exact Family.transfer (q:=Registry.t9_176) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_176 h)
  · exact Family.transfer (q:=Registry.t9_177) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_177 h)

theorem no8_73 (h : pending) : Family.reject 9 Registry.t8_73 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t9_73) ![0,8,1,2,3,4,5,6,7] (by decide +kernel) (no9_73 h)
  · exact Family.transfer (q:=Registry.t9_166) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (no9_166 h)
  · exact Family.transfer (q:=Registry.t9_211) ![0,5,6,7,1,2,8,3,4] (by decide +kernel) (no9_211 h)
  · exact Family.transfer (q:=Registry.t9_186) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (no9_186 h)
  · exact Family.transfer (q:=Registry.t9_198) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (no9_198 h)
  · exact Family.transfer (q:=Registry.t9_178) ![0,1,2,3,4,5,8,6,7] (by decide +kernel) (no9_178 h)
  · exact Family.transfer (q:=Registry.t9_179) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_179 h)
  · exact Family.transfer (q:=Registry.t9_180) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_180 h)

theorem no8_74 (h : pending) : Family.reject 9 Registry.t8_74 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t9_74) ![0,8,1,2,3,4,5,6,7] (by decide +kernel) (no9_74 h)
  · exact Family.transfer (q:=Registry.t9_167) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (no9_167 h)
  · exact Family.transfer (q:=Registry.t9_216) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (no9_216 h)
  · exact Family.transfer (q:=Registry.t9_187) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (no9_187 h)
  · exact Family.transfer (q:=Registry.t9_188) ![0,1,2,5,6,7,3,4,8] (by decide +kernel) (no9_188 h)
  · exact Family.transfer (q:=Registry.t9_182) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_182 h)
  · exact Family.transfer (q:=Registry.t9_183) ![0,1,2,3,4,5,7,6,8] (by decide +kernel) (no9_183 h)
  · exact Family.transfer (q:=Registry.t9_183) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_183 h)

theorem no8_75 (h : pending) : Family.reject 9 Registry.t8_75 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t9_75) ![0,8,1,2,3,4,5,6,7] (by decide +kernel) (no9_75 h)
  · exact Family.transfer (q:=Registry.t9_168) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (no9_168 h)
  · exact Family.transfer (q:=Registry.t9_217) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (no9_217 h)
  · exact Family.transfer (q:=Registry.t9_188) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (no9_188 h)
  · exact Family.transfer (q:=Registry.t9_199) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (no9_199 h)
  · exact Family.transfer (q:=Registry.t9_183) ![0,1,2,3,4,5,8,6,7] (by decide +kernel) (no9_183 h)
  · exact Family.transfer (q:=Registry.t9_184) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_184 h)
  · exact Family.transfer (q:=Registry.t9_185) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_185 h)

theorem no8_76 (h : pending) : Family.reject 9 Registry.t8_76 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t9_76) ![0,8,1,2,3,4,5,6,7] (by decide +kernel) (no9_76 h)
  · exact Family.transfer (q:=Registry.t9_169) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (no9_169 h)
  · exact Family.transfer (q:=Registry.t9_218) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (no9_218 h)
  · exact Family.transfer (q:=Registry.t9_189) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_189 h)
  · exact Family.transfer (q:=Registry.t9_190) ![0,1,2,3,5,6,7,4,8] (by decide +kernel) (no9_190 h)
  · exact Family.transfer (q:=Registry.t9_190) ![0,1,2,3,4,6,7,5,8] (by decide +kernel) (no9_190 h)
  · exact Family.transfer (q:=Registry.t9_190) ![0,1,2,3,4,5,7,6,8] (by decide +kernel) (no9_190 h)
  · exact Family.transfer (q:=Registry.t9_190) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_190 h)

theorem no8_77 (h : pending) : Family.reject 9 Registry.t8_77 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t9_77) ![0,8,1,2,3,4,5,6,7] (by decide +kernel) (no9_77 h)
  · exact Family.transfer (q:=Registry.t9_170) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (no9_170 h)
  · exact Family.transfer (q:=Registry.t9_219) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (no9_219 h)
  · exact Family.transfer (q:=Registry.t9_190) ![0,1,2,3,4,5,8,6,7] (by decide +kernel) (no9_190 h)
  · exact Family.transfer (q:=Registry.t9_193) ![0,1,2,3,5,4,8,6,7] (by decide +kernel) (no9_193 h)
  · exact Family.transfer (q:=Registry.t9_193) ![0,1,2,3,4,5,8,6,7] (by decide +kernel) (no9_193 h)
  · exact Family.transfer (q:=Registry.t9_191) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_191 h)
  · exact Family.transfer (q:=Registry.t9_192) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_192 h)

theorem no8_78 (h : pending) : Family.reject 9 Registry.t8_78 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t9_78) ![0,8,1,2,3,4,5,6,7] (by decide +kernel) (no9_78 h)
  · exact Family.transfer (q:=Registry.t9_171) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (no9_171 h)
  · exact Family.transfer (q:=Registry.t9_220) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (no9_220 h)
  · exact Family.transfer (q:=Registry.t9_191) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (no9_191 h)
  · exact Family.transfer (q:=Registry.t9_200) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (no9_200 h)
  · exact Family.transfer (q:=Registry.t9_194) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_194 h)
  · exact Family.transfer (q:=Registry.t9_195) ![0,1,2,3,4,5,7,6,8] (by decide +kernel) (no9_195 h)
  · exact Family.transfer (q:=Registry.t9_195) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_195 h)

theorem no8_79 (h : pending) : Family.reject 9 Registry.t8_79 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t9_79) ![0,8,1,2,3,4,5,6,7] (by decide +kernel) (no9_79 h)
  · exact Family.transfer (q:=Registry.t9_172) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (no9_172 h)
  · exact Family.transfer (q:=Registry.t9_221) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (no9_221 h)
  · exact Family.transfer (q:=Registry.t9_192) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (no9_192 h)
  · exact Family.transfer (q:=Registry.t9_201) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (no9_201 h)
  · exact Family.transfer (q:=Registry.t9_195) ![0,1,2,3,4,5,8,6,7] (by decide +kernel) (no9_195 h)
  · exact Family.transfer (q:=Registry.t9_196) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_196 h)
  · exact Family.transfer (q:=Registry.t9_197) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_197 h)

theorem no8_80 (h : pending) : Family.reject 9 Registry.t8_80 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t9_80) ![0,8,1,2,3,4,5,6,7] (by decide +kernel) (no9_80 h)
  · exact Family.transfer (q:=Registry.t9_173) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (no9_173 h)
  · exact Family.transfer (q:=Registry.t9_222) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (no9_222 h)
  · exact Family.transfer (q:=Registry.t9_193) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (no9_193 h)
  · exact Family.transfer (q:=Registry.t9_200) ![0,1,2,3,6,7,4,5,8] (by decide +kernel) (no9_200 h)
  · exact Family.transfer (q:=Registry.t9_201) ![0,1,2,3,6,7,4,5,8] (by decide +kernel) (no9_201 h)
  · exact Family.transfer (q:=Registry.t9_200) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_200 h)
  · exact Family.transfer (q:=Registry.t9_201) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_201 h)

end V13.BranchTen
