import Tables
import Walk
namespace Words6
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

def trans (k : Fin 15) : Label := match k.val with
  | 0 => Equiv.swap 0 1
  | 1 => Equiv.swap 0 2
  | 2 => Equiv.swap 0 3
  | 3 => Equiv.swap 0 4
  | 4 => Equiv.swap 0 5
  | 5 => Equiv.swap 1 2
  | 6 => Equiv.swap 1 3
  | 7 => Equiv.swap 1 4
  | 8 => Equiv.swap 1 5
  | 9 => Equiv.swap 2 3
  | 10 => Equiv.swap 2 4
  | 11 => Equiv.swap 2 5
  | 12 => Equiv.swap 3 4
  | 13 => Equiv.swap 3 5
  | _ => Equiv.swap 4 5

def pool : List Step := [
  ⟨62, 0, 32736, tab5 62⟩,
  ⟨61, 1, 32286, tab5 61⟩,
  ⟨59, 34, 29149, tab5 59⟩,
  ⟨55, 580, 19899, tab5 55⟩,
  ⟨47, 5256, 11127, tab5 47⟩,
  ⟨31, 26896, 5871, tab5 31⟩,
  ⟨60, 0, 32257, tab5 60⟩,
  ⟨58, 32, 29122, tab5 58⟩,
  ⟨57, 3, 28732, tab5 57⟩,
  ⟨54, 576, 19876, tab5 54⟩,
  ⟨53, 517, 19546, tab5 53⟩,
  ⟨51, 102, 17305, tab5 51⟩,
  ⟨46, 5248, 11112, tab5 46⟩,
  ⟨45, 5129, 10902, tab5 45⟩,
  ⟨43, 4266, 9557, tab5 43⟩,
  ⟨39, 1740, 6451, tab5 39⟩,
  ⟨30, 26880, 5872, tab5 30⟩,
  ⟨29, 26641, 5902, tab5 29⟩,
  ⟨27, 24882, 6349, tab5 27⟩,
  ⟨23, 19284, 9387, tab5 23⟩,
  ⟨15, 15768, 16999, tab5 15⟩,
  ⟨56, 0, 28707, tab5 56⟩,
  ⟨52, 512, 19525, tab5 52⟩,
  ⟨50, 96, 17286, tab5 50⟩,
  ⟨49, 7, 17016, tab5 49⟩,
  ⟨44, 5120, 10889, tab5 44⟩,
  ⟨42, 4256, 9546, tab5 42⟩,
  ⟨41, 4107, 9396, tab5 41⟩,
  ⟨38, 1728, 6444, tab5 38⟩,
  ⟨37, 1549, 6354, tab5 37⟩,
  ⟨35, 238, 5905, tab5 35⟩,
  ⟨28, 26624, 5905, tab5 28⟩,
  ⟨26, 24864, 6354, tab5 26⟩,
  ⟨25, 24595, 6444, tab5 25⟩,
  ⟨22, 19264, 9396, tab5 22⟩,
  ⟨21, 18965, 9546, tab5 21⟩,
  ⟨19, 16758, 10889, tab5 19⟩,
  ⟨14, 15744, 17016, tab5 14⟩,
  ⟨13, 15385, 17286, tab5 13⟩,
  ⟨11, 12730, 19525, tab5 11⟩,
  ⟨7, 4060, 28707, tab5 7⟩,
  ⟨48, 0, 16999, tab5 48⟩,
  ⟨40, 4096, 9387, tab5 40⟩,
  ⟨36, 1536, 6349, tab5 36⟩,
  ⟨34, 224, 5902, tab5 34⟩,
  ⟨33, 15, 5872, tab5 33⟩,
  ⟨24, 24576, 6451, tab5 24⟩,
  ⟨20, 18944, 9557, tab5 20⟩,
  ⟨18, 16736, 10902, tab5 18⟩,
  ⟨17, 16407, 11112, tab5 17⟩,
  ⟨12, 15360, 17305, tab5 12⟩,
  ⟨10, 12704, 19546, tab5 10⟩,
  ⟨9, 12315, 19876, tab5 9⟩,
  ⟨6, 4032, 28732, tab5 6⟩,
  ⟨5, 3613, 29122, tab5 5⟩,
  ⟨3, 510, 32257, tab5 3⟩]

def full : ℕ := tab5 0
theorem checked : flags tab5 trans [] pool := by decide +kernel
theorem distinct : (pool.map Step.m).Nodup := by decide +kernel
theorem rest : ∀ m : Mask, m ∉ pool.map Step.m → tab5 m = full := by decide +kernel
theorem sufficient (h : walk pool 7 32767 full) :
    ∀ S : Fam, S.card ≤ 7 → Real (· ∈ S) :=
  by_walk tab5 trans pool full table_sound checked distinct rest h
#print axioms sufficient
end Words6
