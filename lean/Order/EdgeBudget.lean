import Order.SmallLists
import Orient.Couple

noncomputable section
open LJ MeasureTheory Real Finset
open scoped RealInnerProductSpace
namespace Orient.Vib.Mod
open Concrete FinVol Cpl

private lemma plane_budget {d : ℕ} {K : Vec d → ℝ} {P : Measure (Vec d)}
    (hk : SmoothEnergy K) (hp : Boltzmann K P) (center : ∀ v, (∫ z, ⟪v,z⟫ ∂P) = 0)
    (L : Vec d →L[ℝ] Plane) {b : ℝ} (hb : 0 ≤ b)
    (dual : ∀ x v, ‖L v‖^2 ≤ b * D₂ K x v v) :
    Budget P (fun z => ‖L z‖^2) (2*b) := by
  have := hp.1
  have component (i : Fin 2) : Budget P (fun z => ‖L z i‖^2) b := by
    let f := coord L i
    have g : MemLp f 2 P := by
      simpa only [InnerProductSpace.toDual_symm_apply] using
        Orient.Couple.coord_L2 hk hp ((InnerProductSpace.toDual ℝ (Vec d)).symm f)
    have mean : (∫ z, f z ∂P) = 0 := by
      simpa only [InnerProductSpace.toDual_symm_apply] using
        center ((InnerProductSpace.toDual ℝ (Vec d)).symm f)
    have bound (x v) : (fderiv ℝ f x v)^2 ≤ b * D₂ K x v v := by
      rw [f.fderiv, ← sq_abs]
      exact (pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le (L v) i) 2).trans (dual x v)
    have w := brascampLieb d _ hk _ hp f f.contDiff g (fun _ => b) (integrable_const _)
      bound (fun _ => hb)
    simp only [mean, sub_zero, integral_const, probReal_univ, one_smul] at w
    simp only [Real.norm_eq_abs, sq_abs]
    exact ⟨g.integrable_sq, w⟩
  simp_rw [EuclideanSpace.norm_sq_eq]
  simpa using Budget.sum (s := univ) (fun i _ => component i)

lemma Valid.spoke_budget {a : Params} {U : Correction} {x c C t : ℝ} {M : ℕ}
    (p : Valid a U x c C M) (k n : ℕ) (ht : 0 < t) (i : Sites M) (j : Fin 6) :
    Budget (measure (regularBase a U k x n) t)
      (fun z : Vec (dim M) => ‖periodic ((pack M).symm z) i (Local.eu j) - (pack M).symm z i‖^2)
      (2*(1/c)) := by
  have hm := (Nat.zero_le _).trans_lt i.1.isLt
  let site := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Sites M => Plane)
  let diff := site (translation hm (Local.eu j) i) - site i
  let L := diff.comp (pack M).symm.toContinuousLinearMap
  have eq (z : Vec (dim M)) :
      L z = periodic ((pack M).symm z) i (Local.eu j) - (pack M).symm z i := by
    rw [reindex hm]
    rfl
  have hc := p.forms.lo
  simp_rw [← eq]
  refine plane_budget (p.energy k n ht 0) (p.gibbs k n ht 0) (Mod.mean (p.homogeneous k n) ht)
    L (by positivity) ?_
  intro z v
  rw [eq, one_div, le_inv_mul_iff₀ hc]
  have h := spoke_bound ((pack M).symm v) i j 0
  rw [edge, zero_add, at_zero] at h
  exact (mul_le_mul_of_nonneg_left h hc.le).trans
    ((le_add_of_nonneg_right (by positivity)).trans (p.lower k n t 0 z v))

theorem Valid.edge_budget {a : Params} {U : Correction} {x c C t : ℝ} {M : ℕ}
    (p : Valid a U x c C M) (k n : ℕ) (ht : 0 < t) :
    Budget (measure (regularBase a U k x n) t)
      (fun z : Vec (dim M) => edges ((pack M).symm z)) ((6/c)*sites M) := by
  have direction (j : Fin 6) := Budget.sum (s := univ) (fun i _ => p.spoke_budget k n ht i j)
  have total := ((direction 0).add (direction 1)).add (direction 2)
  rw [show Local.eu 0 = e by decide, show Local.eu 1 = R e by decide,
    show Local.eu 2 = R (R e) by decide] at total
  refine total.mono ?_
  simp only [sum_const, card_univ, Sites, Fintype.card_prod, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_mul, sites]
  exact le_of_eq (by ring)

end Orient.Vib.Mod
