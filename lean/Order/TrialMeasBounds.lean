import Order.SeamOutput
import Orient.Swap.Str.Periodic

/-! Uniform lower bounds at fixed periods and channel. The two periodic
branches share the comparison with the physical weight. -/
noncomputable section
open LJ LJ.Local Real
open scoped Classical
namespace Orient.Swap.Str.Trial
open Concrete

variable {a : Params} {U : Correction} {j : ℕ} {p q : Period} {ν : Channel} {e : Seam}

private lemma remove_pin (rs : RefillScale a) (he : e ∈ (run a U).seams j p ν) :
    unpinned (run a U) j p q ν e ≤ -(run a U).logWeight j p q ν e := by
  have lb : 0 ≤ log a.β := log_nonneg (by linarith only [rs.large])
  have sub : supplied (a.R j) true false ⊆ supplied (a.R j) true e.periodic := by
    intro v hv
    obtain ⟨lo,hi⟩ := annulus_mem.mp hv
    exact in_supplied lo hi
  rw [weight_terms he]
  refine le_trans ?_ (le_add_of_nonneg_right ?_)
  · refine le_trans (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) lb))
      (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr
        (Nat.cast_le.mpr (Finset.card_le_card sub))) lb))
  split
  · unfold pinEnergy
    positivity
  exact le_rfl

private lemma periodic_bound (c : End.Context a U j p q ν) (hi : (run a U).Input j)
    (ref : End.referenceSeam (run a U) j p q ν) :
    ∃ b : ℝ, ∀ e ∈ (run a U).seams j p ν, e.periodic = true →
      b ≤ unpinned (run a U) j p q ν e := by
  let r := run a U
  have hb := c.cold.1
  have hκ : 0 < a.κ := c.valid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨N,count⟩ := count_domain c.η q
  let B := |a.β*a.μ| * N + (a.β*(N*|pairTail a.w a.η a.η|) + N*|a.budget j|)
  refine ⟨-B-a.margin j/3,fun e he ht => ?_⟩
  obtain ⟨hs,dom,pos,err⟩ := ref e he ht
  have hl := c.usable e
  have long := c.long e
  rw [seamPeriod,ite_eq_left ht] at hl long
  have hq : a.η ≤ q.L := by linarith only [long,c.lp,c.bounds.1,c.bounds.2]
  have card := count e.physical hs dom
  have energy := energy_bound a.w c.η hq hs dom
  have corr := correction_bound (hi.1 j le_rfl) hl hs dom
  have sm : r.smooth j q e.physical ≤ a.β*(N*|pairTail a.w a.η a.η|) + N*|a.budget j| := by
    rw [Run.smooth,neg_mul,← mul_neg]
    exact add_le_add (mul_le_mul_of_nonneg_left ((neg_le_abs _).trans (energy.trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr card) (abs_nonneg _)))) hb.le)
      ((le_abs_self _).trans (corr.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr card)
        (abs_nonneg _))))
  have wt : log (r.W j q e.physical) ≤ B := by
    apply (log_le_iff_le_exp pos).mpr
    rw [Run.W,mul_assoc]
    exact (mul_le_of_le_one_right (exp_pos _).le
      (mul_range (hard_range ..) (bits_range (a := a) (U := U) j q e.physical e.physical)).2).trans
      (exp_le_exp.mpr (add_le_add (chem_bound hb hκ card) sm))
  change |unpinned r j p q ν e + log (r.W j q e.physical)| ≤ a.margin j/3 at err
  change -B-a.margin j/3 ≤ unpinned r j p q ν e
  linarith only [wt,(abs_le.mp err).1]

private lemma prescribed_bound (c : End.Context a U j p q ν) (rs : RefillScale a)
    (hi : (run a U).Input j) :
    ∃ b : ℝ, ∀ e ∈ (run a U).seams j p ν, e.periodic = false →
      b ≤ unpinned (run a U) j p q ν e := by
  let r := run a U
  obtain ⟨N,count⟩ := count_domain c.η p
  have hκ : 0 < a.κ := c.valid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have poly := polygon_radius (l := r.spacing) (p := p) (ν := ν) c.Rpos
    (zero_lt_one.trans_le (K_large a)) (old_of_Zo c.positive)
  refine ⟨-(|a.β*a.μ| * N - r.chem j p ν.2.1) - 4*(a.R j:ℝ)^8,fun e he ht => ?_⟩
  obtain ⟨hs,_,inside',outside⟩ := End.prescribed he ht
  have card : (ν.2.1 ∪ e.physical).card ≤ N := by
    apply count _ hs
    intro x hx
    rcases Finset.mem_union.mp hx with g|g
    · exact (outside x g).1
    exact (inside' x g).1
  have chem : r.chem j p (ν.2.1 ∪ e.physical) ≤ |a.β*a.μ| * N := chem_bound c.cold.1 hκ card
  have loc := local_polynomial rs c.num c.valid hi hs fun x hx => poly _ (inside' x hx)
  have pos : 0 < r.gamma j p ν e.physical := by
    have h := he.2.2
    simp only [ht,Bool.false_eq_true,↓reduceIte] at h
    exact h.1
  have wt := (log_le_iff_le_exp pos).mpr (gamma_range (a := a) (U := U) j p ν e.physical).2
  simp only [unpinned,ht,Bool.false_eq_true,↓reduceIte]
  exact sub_le_sub (neg_le_neg (wt.trans (sub_le_sub chem le_rfl))) (abs_le.mp loc).2

lemma lower (c : End.Context a U j p q ν) (rs : RefillScale a)
    (hi : (run a U).Input j) (ref : End.referenceSeam (run a U) j p q ν) :
    ∃ b : ℝ, ∀ e ∈ (run a U).seams j p ν, b ≤ -(run a U).logWeight j p q ν e := by
  obtain ⟨P,hP⟩ := periodic_bound c hi ref
  obtain ⟨D,hD⟩ := prescribed_bound c rs hi
  refine ⟨min P D,fun e he => le_trans ?_ (remove_pin rs he)⟩
  cases ht : e.periodic
  · exact (min_le_right _ _).trans (hD e he ht)
  exact (min_le_left _ _).trans (hP e he ht)

end Orient.Swap.Str.Trial
