import Orient.Evo.Low.Tails
import Orient.Evo.Low.Trigger

noncomputable section
open LJ LJ.Local LJ.Exp Set Filter
open scoped Classical ENNReal Fin.CommRing
namespace Orient.Evo.Low
open Concrete

variable {M : ℕ} [NeZero M] {u : Field M} {a : Params} {l : ℝ}

lemma rel_distance (h : Edges u (810*(a.b*Real.sqrt a.β))) (b : 0 < a.b)
    (β : 0 < a.β) (hl : 0 < l) (i : Site M) (v w : Lattice) :
    |‖rel a l u i v - rel a l u i w‖ - l*‖Rigid.T (v-w)‖| ≤
      1620*a.b * ‖Rigid.T (v-w)‖ := by
  rw [← norm_scaled hl.le]
  refine (abs_norm_sub_norm_le _ _).trans ?_
  simp only [rel,Pi.add_apply,Pi.smul_apply,add_sub_add_comm,triPoint_sub,add_sub_cancel_left,
    ← smul_sub,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ (Real.sqrt a.β)⁻¹)]
  rw [inv_mul_le_iff₀ (by positivity)]
  linarith [delta_norm h b i v w]

lemma rel_zero (a : Params) (l : ℝ) (u : Field M) (i : Site M) : rel a l u i 0 = 0 := by
  simp [rel,delta_zero,show triPoint l 0 = 0 by ext i; fin_cases i <;> simp [triPoint]]

lemma rel_lower (h : Edges u (810*(a.b*Real.sqrt a.β))) (b : 0 < a.b)
    (β : 0 < a.β) (hl : 0 < l) (sm : 1620*a.b ≤ l/2) (i : Site M) (v : Lattice) :
    l/2 * ‖Rigid.T v‖ ≤ ‖rel a l u i v‖ := by
  have z := (abs_le.mp (rel_distance h b β hl i v 0)).1
  rw [rel_zero,sub_zero,sub_zero] at z
  linarith [mul_le_mul_of_nonneg_right sm (norm_nonneg (Rigid.T v))]

def pairPart (a : Params) (l : ℝ) {M : ℕ} (u : Field M) :=
  ∑ i, (∑ v ∈ offsets (M/4:ℝ), pair a (triPoint l v) (delta u i v))/2

lemma pair_exact (h : Edges u (810*(a.b*Real.sqrt a.β))) (b : 0 < a.b)
    (β : 0 < a.β) (hl : 0 < l) (tiny : 1620*a.b ≤ a.pairTol*l) :
    pairPart a l u = a.β/2 * ∑ i, ∑ v ∈ offsets (M/4:ℝ),
      (V a (rel a l u i v) - V a (triPoint l v)) := by
  unfold pairPart
  rw [← Finset.sum_div,Finset.sum_comm]
  conv_rhs => arg 2; rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl (fun v hv => sum_pair h b β hl tiny (mem_offsets.mp hv).1),
    ← Finset.mul_sum]
  ring

def TailSmall (a : Params) :=
  0 < a.pairTol ∧ 1620*a.b ≤ a.pairTol*a.η ∧
    ∀ j, a.β*(a.M j:ℝ)^2*(sixth a.w a.η * (64/(a.M j:ℝ)^3)*series3) ≤ 1/2

lemma tail_small (w : Window) : ∀ᶠ a in table w, TailSmall a := by
  apply table_iff.mpr
  refine .of_forall fun q₀ => ?_
  filter_upwards [self_mem_nhdsWithin] with η hη
  change 0 < η at hη
  intro L _ Ct _ ct _
  have u := after (by decide : 9 < 26) (fun h => 1620*h 3/η)
    (by intro h j hj t; simp [Function.update_of_ne (by omega : 3 ≠ j)])
  filter_upwards [u,knobs_large (by decide : 3 < 26) 0,knobs_large (by decide : 14 < 26) 0]
    with h d hp hB
  have b : 0 < h 9 := lt_trans (by positivity) d
  filter_upwards [eventually_ge_atTop (128*sixth w η*series3),eventually_gt_atTop (0:ℝ)]
    with β hβ hb
  intro t _
  let a := sample w q₀ η L Ct ct h β t
  refine ⟨inv_pos.mpr hp,?_,?_⟩
  · change 1620*(h 9)⁻¹ ≤ (h 3)⁻¹*η
    field_simp
    linarith [(div_lt_iff₀ hη).mp d]
  intro j
  have c : 1 ≤ a.B := Nat.ceil_pos.mpr hB
  have l : β^2 ≤ (a.M j:ℝ) := by
    unfold Params.M Params.R
    rw [Nat.cast_mul,Nat.cast_mul]
    have q := (Nat.le_ceil (β^2)).trans (le_mul_of_one_le_right (Nat.cast_nonneg _)
      (show (1:ℝ) ≤ ↑(a.B^j) by exact_mod_cast one_le_pow₀ c))
    change β^2 ≤ (↑(100:ℕ):ℝ)*(⌈β^2⌉₊*↑(a.B^j))
    norm_num at q ⊢
    linarith [sq_nonneg β]
  have m : 0 < (a.M j:ℝ) := lt_of_lt_of_le (by positivity) l
  change β*(a.M j:ℝ)^2*(sixth w η * (64/(a.M j:ℝ)^3)*series3) ≤ 1/2
  field_simp
  linarith [mul_le_mul_of_nonneg_right hβ hb.le]

variable {r : Run} {j : ℕ} {p : Period} [NeZero (r.a.M j)]

theorem pair_bound (v : r.a.Valid) (c : r.a.Cold) (sm : Small r.a) (s : r.Spaced j)
    (t : TailSmall r.a) (ref : r.reference j p) {u : Field (r.a.M j)}
    (h : Edges u (810*(r.a.b*Real.sqrt r.a.β))) (x : Plane)
    (inj : Function.Injective (net r j p u x))
    (card : (physical p (placeField r j p u x)).card = r.a.M j ^ 2) :
    r.a.β * p.energy r.a.w.m r.a.w.n (points (physical p (placeField r j p u x))) ≤
      r.a.β*(r.a.M j:ℝ)^2*eT r.a.w.m r.a.w.n (r.tRef j) + pairPart r.a (r.spacing j) u + 1/2 := by
  let a := r.a
  let l := r.spacing j
  let C := sixth a.w a.η
  let I := offsets (a.M j/4:ℝ)
  let T := C * (64/(a.M j:ℝ)^3)*series3
  let E := eT a.w.m a.w.n (r.tRef j)
  have η := v.2.2.1
  have b := v.2.2.2.2.2.2.2.1
  have β := c.1
  have low : 16*r.a.η ≤ l := sm.2.2 _ (s.1 j le_rfl).1
  have lp : 0 < l := by linarith
  have tiny : 1620*r.a.b ≤ r.a.pairTol*l := t.2.1.trans
    (mul_le_mul_of_nonneg_left (by linarith : r.a.η ≤ l) t.1.le)
  have near : 1620*r.a.b ≤ l/2 := by linarith [sm.2.1]
  have pos := (sixth_pos r.a.w η).le
  have e : E = (1/2:ℝ) * ∑' v : Nonzero, V a (triPoint l v.val) :=
    (latEnergy_ell (hn a.w) a.w.hm (show 0 < r.tRef j by
      linarith [v.2.2.2.1,(s.1 j le_rfl).1.1])).symm
  have z := cut_compare (NeZero.pos (r.a.M j)) (f := fun q => -V a (triPoint l q)) pos
    (fun w => by
      rw [abs_neg]
      apply sixth_le _ η
      rw [norm_scaled lp.le]
      exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  rw [tsum_neg,Finset.sum_neg_distrib] at z
  let F := fun i => ∑' w : Nonzero, V a (rel a l u i w.val)
  let D := fun i => ∑ w ∈ I, (V a (rel a l u i w) - V a (triPoint l w))
  have point (i) : F i ≤ 2*E + D i + 2*T := by
    have q := cut_compare (NeZero.pos (r.a.M j)) (f := fun w => V a (rel a l u i w)) pos
      (fun w => sixth_le _ η _ ((mul_le_mul_of_nonneg_right
        (show r.a.η ≤ l/2 by linarith) (norm_nonneg _)).trans (rel_lower h b β lp near _ _)))
    unfold F D T I C
    rw [e,Finset.sum_sub_distrib]
    linarith
  have q := Finset.sum_le_sum (s := Finset.univ) (fun i _ => point i)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_prod,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul] at q
  rw [energy_images ref inj card,pair_exact h b β lp tiny]
  change a.β*(1/2 * ∑ i, F i) ≤ a.β*(a.M j:ℝ)^2*E + a.β/2*(∑ i, D i) + 1/2
  have tt : a.β*(a.M j:ℝ)^2*T ≤ 1/2 := t.2.2 j
  linarith [mul_le_mul_of_nonneg_left q (show 0 ≤ a.β from β.le)]

end Orient.Evo.Low
