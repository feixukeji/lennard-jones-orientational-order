import Order.CollarSlots
import Order.ForceData

noncomputable section
open LJ Real Finset
open scoped RealInnerProductSpace
namespace Orient.Vib.Block
open Concrete FinVol

def unitPlane (j : Fin 2) : Plane := EuclideanSpace.single j 1

theorem unitPlane_norm (j) : ‖unitPlane j‖ = 1 := by
  rw [unitPlane, PiLp.norm_single, norm_one]

theorem axis_atom {M N : ℕ} (r : Fin N ↪ Sites M) (v : Fin N) (j : Fin 2) :
    Mod.embed r (Mod.axis v j) = Mod.pack M (Mod.atom (r v) (unitPlane j)) := by
  refine ext_inner_right ℝ fun z => ?_
  obtain ⟨u, rfl⟩ := (Mod.pack M).surjective z
  rw [Mod.axis_value, ContinuousLinearEquiv.symm_apply_apply, Mod.pack_inner,
    sum_eq_single_of_mem (r v) (mem_univ _)]
  · simp [Mod.atom, unitPlane, EuclideanSpace.inner_single_left]
  intro i _ ne
  simp [Mod.atom, ne]

theorem slots_field {M : ℕ} (hm : 0 < M) (i : Sites M) (D : Finset Lattice) (fit : Fits D M)
    (P : Patch) :
    let F := fun j => Mod.atom (translation hm (slot D j).1 i) (unitPlane (slot D j).2)
    let Z := ∑ j, (P (slot D j).1 (slot D j).2) • F j
    (∀ v ∈ D, Z (translation hm v i) = P v) ∧
      ∀ j, (∀ v ∈ D, translation hm v i ≠ j) → Z j = 0 := by
  intro F Z
  obtain ⟨e, he⟩ := slot_equiv D
  have coords (x : Plane) : ∑ d, x d • unitPlane d = x := by
    ext d
    fin_cases d <;> simp [Fin.sum_univ_two, unitPlane]
  have value (j : Sites M) :
      Z j = ∑ v : ↥D, if j = translation hm v.val i then P v.val else 0 := by
    let T (p : ↥D × Fin 2) :=
      P p.1.val p.2 • Mod.atom (translation hm p.1.val i) (unitPlane p.2) j
    simp only [Z, F, ← he, Finset.sum_apply, Pi.smul_apply]
    change (∑ l, T (e l)) = _
    rw [Equiv.sum_comp, Fintype.sum_prod_type]
    refine sum_congr rfl fun v _ => ?_
    by_cases eq : j = translation hm v.val i
    · simpa only [T, Mod.atom, ite_eq_left eq] using coords (P v.val)
    simp [T, Mod.atom, eq]
  constructor
  · intro v hv
    rw [value, sum_eq_single_of_mem (⟨v, hv⟩ : ↥D) (mem_univ _)]
    · exact ite_eq_left rfl
    intro w _ ne
    obtain ⟨a, b, c, d⟩ := fit v hv w.val w.property
    exact ite_eq_right fun eq => ne (Subtype.ext (Mod.local_inj hm i a b c d eq).symm)
  intro j off
  rw [value]
  exact sum_eq_zero fun v _ => ite_eq_right (off v.val v.property).symm

end Orient.Vib.Block
