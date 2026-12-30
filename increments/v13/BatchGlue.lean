import Triangle
namespace V13.TenTable

theorem glue {α : Type} {a b : List α} {f : α → Bool}
    (l : a.all f = true) (r : b.all f = true) : (a++b).all f = true := by
  rw [List.all_append,l,r];rfl
end V13.TenTable
