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

theorem not8_56 (h : pending) : reject t8_56 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t9_56) ![0,8,1,2,3,4,5,6,7] (by decide +kernel) (not9_56 h)
  · exact transfer (q:=t9_149) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (not9_149 h)
  · exact transfer (q:=t9_213) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (not9_213 h)
  · exact transfer (q:=t9_128) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (not9_128 h)
  · exact transfer (q:=t9_135) ![0,1,2,3,4,5,8,6,7] (by decide +kernel) (not9_135 h)
  · exact transfer (q:=t9_138) ![0,1,2,3,4,5,8,6,7] (by decide +kernel) (not9_138 h)
  · exact transfer (q:=t9_136) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_136 h)
  · exact transfer (q:=t9_137) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_137 h)

theorem not8_57 (h : pending) : reject t8_57 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t9_57) ![0,8,1,2,3,4,5,6,7] (by decide +kernel) (not9_57 h)
  · exact transfer (q:=t9_150) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (not9_150 h)
  · exact transfer (q:=t9_214) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (not9_214 h)
  · exact transfer (q:=t9_129) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (not9_129 h)
  · exact transfer (q:=t9_136) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (not9_136 h)
  · exact transfer (q:=t9_139) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_139 h)
  · exact transfer (q:=t9_140) ![0,1,2,3,4,5,7,6,8] (by decide +kernel) (not9_140 h)
  · exact transfer (q:=t9_140) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_140 h)

theorem not8_58 (h : pending) : reject t8_58 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t9_58) ![0,8,1,2,3,4,5,6,7] (by decide +kernel) (not9_58 h)
  · exact transfer (q:=t9_151) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (not9_151 h)
  · exact transfer (q:=t9_215) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (not9_215 h)
  · exact transfer (q:=t9_130) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (not9_130 h)
  · exact transfer (q:=t9_137) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (not9_137 h)
  · exact transfer (q:=t9_140) ![0,1,2,3,4,5,8,6,7] (by decide +kernel) (not9_140 h)
  · exact transfer (q:=t9_141) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_141 h)
  · exact transfer (q:=t9_142) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_142 h)

theorem not8_59 (h : pending) : reject t8_59 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t9_59) ![0,8,1,2,3,4,5,6,7] (by decide +kernel) (not9_59 h)
  · exact transfer (q:=t9_152) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (not9_152 h)
  · exact transfer (q:=t9_153) ![0,4,5,6,7,1,3,2,8] (by decide +kernel) (not9_153 h)
  · exact transfer (q:=t9_153) ![0,4,5,6,7,1,2,3,8] (by decide +kernel) (not9_153 h)
  · exact transfer (q:=t9_143) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_143 h)
  · exact transfer (q:=t9_144) ![0,1,2,3,4,6,7,5,8] (by decide +kernel) (not9_144 h)
  · exact transfer (q:=t9_144) ![0,1,2,3,4,5,7,6,8] (by decide +kernel) (not9_144 h)
  · exact transfer (q:=t9_144) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_144 h)

theorem not8_60 (h : pending) : reject t8_60 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t9_60) ![0,8,1,2,3,4,5,6,7] (by decide +kernel) (not9_60 h)
  · exact transfer (q:=t9_153) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (not9_153 h)
  · exact transfer (q:=t9_178) ![0,1,3,2,8,4,5,6,7] (by decide +kernel) (not9_178 h)
  · exact transfer (q:=t9_178) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (not9_178 h)
  · exact transfer (q:=t9_144) ![0,1,2,3,4,5,8,6,7] (by decide +kernel) (not9_144 h)
  · exact transfer (q:=t9_147) ![0,1,2,3,4,5,8,6,7] (by decide +kernel) (not9_147 h)
  · exact transfer (q:=t9_145) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_145 h)
  · exact transfer (q:=t9_146) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_146 h)

theorem not8_61 (h : pending) : reject t8_61 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t9_61) ![0,8,1,2,3,4,5,6,7] (by decide +kernel) (not9_61 h)
  · exact transfer (q:=t9_154) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (not9_154 h)
  · exact transfer (q:=t9_179) ![0,1,3,2,8,4,5,6,7] (by decide +kernel) (not9_179 h)
  · exact transfer (q:=t9_179) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (not9_179 h)
  · exact transfer (q:=t9_145) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (not9_145 h)
  · exact transfer (q:=t9_148) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_148 h)
  · exact transfer (q:=t9_149) ![0,1,2,3,4,5,7,6,8] (by decide +kernel) (not9_149 h)
  · exact transfer (q:=t9_149) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_149 h)

theorem not8_62 (h : pending) : reject t8_62 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t9_62) ![0,8,1,2,3,4,5,6,7] (by decide +kernel) (not9_62 h)
  · exact transfer (q:=t9_155) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (not9_155 h)
  · exact transfer (q:=t9_180) ![0,1,3,2,8,4,5,6,7] (by decide +kernel) (not9_180 h)
  · exact transfer (q:=t9_180) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (not9_180 h)
  · exact transfer (q:=t9_146) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (not9_146 h)
  · exact transfer (q:=t9_149) ![0,1,2,3,4,5,8,6,7] (by decide +kernel) (not9_149 h)
  · exact transfer (q:=t9_150) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_150 h)
  · exact transfer (q:=t9_151) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_151 h)

theorem not8_63 (h : pending) : reject t8_63 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t9_63) ![0,8,1,2,3,4,5,6,7] (by decide +kernel) (not9_63 h)
  · exact transfer (q:=t9_156) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (not9_156 h)
  · exact transfer (q:=t9_166) ![0,1,3,4,2,8,5,6,7] (by decide +kernel) (not9_166 h)
  · exact transfer (q:=t9_166) ![0,1,2,4,3,8,5,6,7] (by decide +kernel) (not9_166 h)
  · exact transfer (q:=t9_166) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (not9_166 h)
  · exact transfer (q:=t9_153) ![0,1,2,3,4,5,8,6,7] (by decide +kernel) (not9_153 h)
  · exact transfer (q:=t9_154) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_154 h)
  · exact transfer (q:=t9_155) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_155 h)

theorem not8_64 (h : pending) : reject t8_64 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t9_64) ![0,8,1,2,3,4,5,6,7] (by decide +kernel) (not9_64 h)
  · exact transfer (q:=t9_157) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_157 h)
  · exact transfer (q:=t9_158) ![0,1,3,4,5,6,7,2,8] (by decide +kernel) (not9_158 h)
  · exact transfer (q:=t9_158) ![0,1,2,4,5,6,7,3,8] (by decide +kernel) (not9_158 h)
  · exact transfer (q:=t9_158) ![0,1,2,3,5,6,7,4,8] (by decide +kernel) (not9_158 h)
  · exact transfer (q:=t9_158) ![0,1,2,3,4,6,7,5,8] (by decide +kernel) (not9_158 h)
  · exact transfer (q:=t9_158) ![0,1,2,3,4,5,7,6,8] (by decide +kernel) (not9_158 h)
  · exact transfer (q:=t9_158) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_158 h)

theorem not8_65 (h : pending) : reject t8_65 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t9_65) ![0,8,1,2,3,4,5,6,7] (by decide +kernel) (not9_65 h)
  · exact transfer (q:=t9_158) ![0,1,2,3,4,5,8,6,7] (by decide +kernel) (not9_158 h)
  · exact transfer (q:=t9_161) ![0,1,3,4,5,2,8,6,7] (by decide +kernel) (not9_161 h)
  · exact transfer (q:=t9_161) ![0,1,2,4,5,3,8,6,7] (by decide +kernel) (not9_161 h)
  · exact transfer (q:=t9_161) ![0,1,2,3,5,4,8,6,7] (by decide +kernel) (not9_161 h)
  · exact transfer (q:=t9_161) ![0,1,2,3,4,5,8,6,7] (by decide +kernel) (not9_161 h)
  · exact transfer (q:=t9_159) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_159 h)
  · exact transfer (q:=t9_160) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_160 h)

theorem not8_66 (h : pending) : reject t8_66 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t9_66) ![0,8,1,2,3,4,5,6,7] (by decide +kernel) (not9_66 h)
  · exact transfer (q:=t9_159) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (not9_159 h)
  · exact transfer (q:=t9_167) ![0,1,3,4,2,8,5,6,7] (by decide +kernel) (not9_167 h)
  · exact transfer (q:=t9_167) ![0,1,2,4,3,8,5,6,7] (by decide +kernel) (not9_167 h)
  · exact transfer (q:=t9_167) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (not9_167 h)
  · exact transfer (q:=t9_162) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_162 h)
  · exact transfer (q:=t9_163) ![0,1,2,3,4,5,7,6,8] (by decide +kernel) (not9_163 h)
  · exact transfer (q:=t9_163) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_163 h)

theorem not8_67 (h : pending) : reject t8_67 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t9_67) ![0,8,1,2,3,4,5,6,7] (by decide +kernel) (not9_67 h)
  · exact transfer (q:=t9_160) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (not9_160 h)
  · exact transfer (q:=t9_168) ![0,1,3,4,2,8,5,6,7] (by decide +kernel) (not9_168 h)
  · exact transfer (q:=t9_168) ![0,1,2,4,3,8,5,6,7] (by decide +kernel) (not9_168 h)
  · exact transfer (q:=t9_168) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (not9_168 h)
  · exact transfer (q:=t9_163) ![0,1,2,3,4,5,8,6,7] (by decide +kernel) (not9_163 h)
  · exact transfer (q:=t9_164) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_164 h)
  · exact transfer (q:=t9_165) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_165 h)

theorem not8_68 (h : pending) : reject t8_68 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t9_68) ![0,8,1,2,3,4,5,6,7] (by decide +kernel) (not9_68 h)
  · exact transfer (q:=t9_161) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (not9_161 h)
  · exact transfer (q:=t9_181) ![0,1,3,2,8,4,5,6,7] (by decide +kernel) (not9_181 h)
  · exact transfer (q:=t9_181) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (not9_181 h)
  · exact transfer (q:=t9_167) ![0,1,2,3,6,7,4,5,8] (by decide +kernel) (not9_167 h)
  · exact transfer (q:=t9_168) ![0,1,2,3,6,7,4,5,8] (by decide +kernel) (not9_168 h)
  · exact transfer (q:=t9_167) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_167 h)
  · exact transfer (q:=t9_168) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_168 h)

theorem not8_69 (h : pending) : reject t8_69 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t9_69) ![0,8,1,2,3,4,5,6,7] (by decide +kernel) (not9_69 h)
  · exact transfer (q:=t9_162) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (not9_162 h)
  · exact transfer (q:=t9_182) ![0,1,3,2,8,4,5,6,7] (by decide +kernel) (not9_182 h)
  · exact transfer (q:=t9_182) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (not9_182 h)
  · exact transfer (q:=t9_169) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_169 h)
  · exact transfer (q:=t9_170) ![0,1,2,3,4,6,7,5,8] (by decide +kernel) (not9_170 h)
  · exact transfer (q:=t9_170) ![0,1,2,3,4,5,7,6,8] (by decide +kernel) (not9_170 h)
  · exact transfer (q:=t9_170) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_170 h)

end V13.Registry
