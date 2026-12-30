import Orient.Design.Range
import Orient.Design.Book

noncomputable section
namespace Orient

-- Table 1 and §§2–8: shared concrete data, no proof fields.
def D : Design := ⟨{a | Concrete.Numeric a}, Concrete.run, Concrete.Code.book⟩

theorem start : Start D := by
  intro a _ _ _ U _
  exact ⟨rfl,rfl⟩

end Orient
