import Orient.Evo.Forget
import Orient.Design.Timing

/-! Reuse translations of the pinned crystal. A uniform bound on the sum of
the pin weights pays for forgetting the root and for conditioning. -/
noncomputable section
open LJ LJ.Local Set MeasureTheory Filter
open scoped ENNReal Classical
namespace Orient.Evo

abbrev Grid (n : ℕ) := Fin n × Fin n
def offset {n : ℕ} (i : Grid n) := triPoint 1 (i.1.val,i.2.val)

lemma offset_norm {n : ℕ} (i : Grid n) : ‖offset i‖ ≤ 2*n := by
  have a : (i.1.val:ℝ) ≤ n := Nat.cast_le.mpr i.1.isLt.le
  have b : (i.2.val:ℝ) ≤ n := Nat.cast_le.mpr i.2.isLt.le
  apply le_of_sq_le_sq _ (by positivity)
  rw [offset,norm_triPoint_sq,hexNat_cast]
  push_cast
  nlinarith [pow_le_pow_left₀ (by positivity) a 2,pow_le_pow_left₀ (by positivity) b 2,
    mul_le_mul a b (by positivity) (by positivity)]

private lemma offset_sep (n : ℕ) : Sep 1 (@offset n) Finset.univ := by
  intro i _ j _ ne
  have d : ((i.1.val:ℤ),(i.2.val:ℤ)) ≠ ((j.1.val:ℤ),(j.2.val:ℤ)) := by
    simp only [ne_eq,Prod.mk.injEq,Int.ofNat_inj]
    exact fun e => ne (Prod.ext (Fin.ext e.1) (Fin.ext e.2))
  rw [offset,offset,triPoint_sub]
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [norm_triPoint_sq,one_pow,one_mul]
  exact one_le_hexNat ⟨_,sub_ne_zero.mpr d⟩

private lemma gauss_le (x : ℝ) : Real.exp (-(x^2/2)) ≤ 16*((1+x^2)^2)⁻¹ := by
  rw [Real.exp_neg,← div_eq_mul_inv,le_div_iff₀ (by positivity),
    inv_mul_le_iff₀ (Real.exp_pos _)]
  have h : 1+x^2 ≤ 4*Real.exp (x^2/4) := by linarith [Real.add_one_le_exp (x^2/4)]
  have a := pow_le_pow_left₀ (by positivity) h 2
  rw [mul_pow,pow_two (Real.exp _),← Real.exp_add,show x^2/4+x^2/4 = x^2/2 by ring] at a
  linarith

lemma pin_nonempty (a : Params) {j : ℕ} (hr : 0 < a.R j) :
    (pinSet (a.R j) (a.M j)).Nonempty := by
  let R := a.R j
  change (pinSet R (100*R)).Nonempty
  have : 0 < R := hr
  refine ⟨(⟨70*R,by omega⟩,⟨50*R,by omega⟩),Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
  simp only [rad]
  omega

def minus {M : ℕ} (u : Field M) (x : Plane) : Field M := fun i => u i-x

lemma pin_minus {R M : ℕ} (h : (pinSet R M).Nonempty) (u : Field M) (x : Plane) :
    pinEnergy R (minus u x) =
      ‖x-((pinSet R M).card:ℝ)⁻¹ • ∑ i ∈ pinSet R M, u i‖^2/2 := by
  have c : ((pinSet R M).card:ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr h).ne'
  rw [pinEnergy,show ∑ i ∈ pinSet R M, minus u x i = _ from Finset.sum_sub_distrib
    (s := pinSet R M) (f := u) (g := fun _ => x),Finset.sum_const,smul_sub,← Nat.cast_smul_eq_nsmul ℝ,
    inv_smul_smul₀ c,norm_sub_rev]

def PinBound (N : ℕ) (C : ℝ) :=
  0 < C ∧ 2*C ≤ (N:ℝ)^2 ∧
  ∀ (R M : ℕ), (pinSet R M).Nonempty → ∀ u : Field M,
    ∑ i : Grid (N*M), (3:ℝ) * Real.exp (-(pinEnergy R (minus u (offset i)))) ≤ C

theorem pin_bound : ∃ (N : ℕ) (C : ℝ), PinBound N C := by
  obtain ⟨K,hk,g⟩ := packing (by norm_num : (0:ℝ) < 1)
  obtain ⟨N,hn⟩ := exists_nat_gt (2*(48*K)+1)
  refine ⟨N,48*K,by positivity,by nlinarith,fun R M h u => ?_⟩
  let z := ((pinSet R M).card:ℝ)⁻¹ • ∑ i ∈ pinSet R M, u i
  have b := mul_le_mul_of_nonneg_left (g _ _ (offset_sep (N*M)) z)
    (by norm_num : (0:ℝ) ≤ 48)
  rw [Finset.mul_sum] at b
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) b
  rw [pin_minus h]
  change 3 * Real.exp (-(‖offset i-z‖^2/2)) ≤ _
  linarith [gauss_le ‖offset i-z‖]

lemma translation_mass {M : ℕ} (n : ℕ) (F : Field M → ℝ≥0∞) :
    (n:ℝ≥0∞)^2 * (∫⁻ u, F u) ≤ ∫⁻ u, ∑ i : Grid n, F (minus u (offset i)) := by
  have b := sum_integral (μ := volume) (fun (i : Grid n) (u : Field M) => F (minus u (offset i)))
  have e (i : Grid n) : (∫⁻ u, F (minus u (offset i))) = ∫⁻ u, F u :=
    (measurePreserving_sub_right volume (fun _ => offset i)).lintegral_comp_emb
      (Homeomorph.subRight _).isClosedEmbedding.measurableEmbedding F
  simpa only [tsum_fintype,e,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Grid,
    Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,pow_two] using b

lemma grid_fits (w : Window) (N : ℕ) :
    ∀ᶠ a in table w, (8:ℝ)*N*a.C ≤ Real.sqrt a.β := by
  apply table_iff.mpr
  refine .of_forall fun _ => .of_forall fun _ _ _ _ _ _ _ => .of_forall fun h => ?_
  filter_upwards [eventually_ge_atTop ((8*N*h 23:ℝ)^2)] with β hb
  exact fun _ _ => Real.le_sqrt_of_sq_le hb

lemma radius_grid {r : Run} {j N : ℕ} {p : Period} (a : Concrete.Numeric r.a)
    (s : r.Spaced j) (ref : r.reference j p) (l : 8*N*r.a.C ≤ Real.sqrt r.a.β)
    (i : Grid (N*r.a.M j)) : ‖offset i‖ ≤ Real.sqrt r.a.β * (p.L/4) := by
  have h : (r.a.M j:ℝ) ≤ r.a.C*p.L := by
    rw [ref]
    have e : 1 ≤ r.a.C*r.spacing j := a.pos _ (s.1 j le_rfl).1
    linarith [mul_le_mul_of_nonneg_left e (Nat.cast_nonneg (α := ℝ) (r.a.M j))]
  refine (offset_norm i).trans ?_
  rw [Nat.cast_mul]
  linarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) N),
    mul_le_mul_of_nonneg_right l p.pos.le]

end Orient.Evo
