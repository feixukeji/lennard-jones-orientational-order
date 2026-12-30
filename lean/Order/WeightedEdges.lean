import Orient.Swap.Str.White

noncomputable section
open LJ Orient.Concrete
open scoped Classical
namespace Orient.Swap.Str

variable {V : Finset Lattice} {h : ℝ}

def edgeWeight (p : Profile V h) (e : Lattice × Fin 6) := min (p.χ (tip e)) (p.χ e.1)

/-- Squared norm in §7.2 with a weight on each directed edge. -/
def stripForm (p : Profile V h) (z : Patch) :=
  mass₂ V z + h^2 * ∑ e ∈ edges V, edgeWeight p e ^ 2 * ‖z (tip e) - z e.1‖^2

theorem strip_contract (hh : 0 < h) (p : Profile V h) (z : Patch) (nz : ∃ i ∈ V, z i ≠ 0) :
    stripForm p (scale p.σ z) < stripForm p z := by
  let y := scale p.χ z
  have mass : mass₂ V (scale p.σ z) + mass₂ V y = mass₂ V z := by
    rw [mass₂, mass₂, mass₂, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [y, scale, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [← add_mul, p.unit i hi, one_mul]
  have pos : 0 < mass₂ V y := by
    obtain ⟨i, hi, hzi⟩ := nz
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _)
      ⟨i, hi, sq_pos_of_pos (norm_pos_iff.mpr (smul_ne_zero (p.pos i hi).ne' hzi))⟩
  have edge (e : Lattice × Fin 6) (he : e ∈ edges V) :
      h^2 * (edgeWeight p e ^ 2 * ‖scale p.σ z (tip e) - scale p.σ z e.1‖^2) ≤
        h^2 * (edgeWeight p e ^ 2 * ‖z (tip e) - z e.1‖^2) +
          (‖y (tip e)‖^2 + ‖y e.1‖^2) / 16 := by
    obtain ⟨m, ht⟩ := Finset.mem_filter.mp he
    have hw : 0 ≤ edgeWeight p e :=
      le_min (p.pos _ ht).le (p.pos _ (Finset.mem_product.mp m).1).le
    have endpoint (i : Lattice) (hi : edgeWeight p e ≤ p.χ i) :
        edgeWeight p e ^ 2 * ‖z i‖^2 ≤ ‖y i‖^2 := by
      simp only [y, scale, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hw hi 2) (sq_nonneg _)
    have pair := mul_le_mul_of_nonneg_left (contract_pair hh p z e he) (sq_nonneg (edgeWeight p e))
    unfold scale
    linarith only [pair, endpoint (tip e) (min_le_left _ _), endpoint e.1 (min_le_right _ _)]
  have total := Finset.sum_le_sum edge
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_div] at total
  unfold stripForm
  linarith only [mass, pos, total, incidence V y]

end Orient.Swap.Str
