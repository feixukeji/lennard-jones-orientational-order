import Orient.Evo.Low.Correction
import Orient.Evo.Low.Neighbourhood

noncomputable section
open LJ LJ.Local Set
open scoped Classical ENNReal Fin.CommRing
namespace Orient.Evo.Low
open Concrete

def ranked {ι : Type} [Fintype ι] (p : Period) (U : Correction) (y : ι → Plane) (i : ι) :=
  rank (Finset.univ.erase i) (fun _ => 1) (increment p U y i)

lemma ranked_sum {ι : Type} [Fintype ι] (p : Period) (U : Correction) (y : ι → Plane)
    (z : U p ∅ = 0) :
    ∑ i, ranked p U y i = U p (physical p y) := by
  have h := rank_sum Finset.univ (fun A : Finset ι => U p (sampleAt p y A))
  rw [show sampleAt p y ∅ = ∅ from Finset.image_empty _,z,sub_zero] at h
  exact h

lemma budget_arith {M K : ℕ} {R b : ℝ} (s : Scale R M K) (hb : b ≤ 1) :
    2*errConst R / ((2:ℝ)^K)^4 +
      ((M:ℝ)^2 * (((2:ℝ)^K/2)^6)⁻¹ + b/(1+2^K)^4) ≤ reserve R / ((2:ℝ)^K)^4 := by
  let t := (2:ℝ)^K
  have ht : 0 < t := by unfold t; positivity
  have l : (M:ℝ)^2 ≤ (16*R*t)^2 := pow_le_pow_left₀ (by positivity) s.back 2
  have e : b/(1+t)^4 ≤ 1/t^4 :=
    (div_le_div_of_nonneg_right hb (by positivity)).trans
      (one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ ht.le (by linarith) 4))
  refine (add_le_add le_rfl (add_le_add (mul_le_mul_of_nonneg_right l (by positivity)) e)).trans ?_
  change 2*errConst R / t^4 + ((16*R*t)^2 * ((t/2)^6)⁻¹ + 1/t^4) ≤ reserve R / t^4
  unfold reserve
  exact le_of_eq (by field_simp; ring)

variable {r : Run} {j : ℕ} {p : Period} [NeZero (r.a.M j)]

lemma zero_actual (r : Run) (j : ℕ) (p : Period) (y : Field (r.a.M j)) :
    r.zeroBit j p (physical p y) = r.U j p (physical p y) := by
  rw [Run.zeroBit,physical,Finset.image_image]
  rfl

lemma correction_bound (v : r.a.Valid) (c : r.a.Cold) (sm : Small r.a)
    (s : r.Spaced j) (t : TailSmall r.a) (ref : r.reference j p)
    (sc : Scales r.a) (input : r.Input j) (hp : r.a.minL j ≤ p.L)
    (hb : r.a.budget j ≤ 1) {u : Field (r.a.M j)}
    (h : Edges u (810*(r.a.b*Real.sqrt r.a.β))) (x : Plane) :
    (r.a.M j:ℝ)^2 * site r.a (r.zeroBit j) (r.spacing j) -
      penalty r.a (r.zeroBit j) (r.spacing j) u ≤
      r.U j p (physical p (placeField r j p u x)) + 1/2 := by
  let R := listRadius r.a
  let M := r.a.M j
  let K := cut R M
  let l := r.spacing j
  let U := r.zeroBit j
  let y := placeField r j p u x
  have η := v.2.2.1
  have b := v.2.2.2.2.2.2.2.1
  have m := clean_small (input.1 j le_rfl)
  have low : 16*r.a.η ≤ l := sm.2.2 _ (s.1 j le_rfl).1
  have lp : 0 < l := by linarith
  have he : r.a.η < l := by linarith
  have tiny : 1620*r.a.b ≤ r.a.pairTol*l := t.2.1.trans
    (mul_le_mul_of_nonneg_left he.le t.1.le)
  have ss : Scale R M K := sc j
  have rp : 0 < R := lt_of_lt_of_le zero_lt_one ss.one
  have cover : 2 ≤ R*l := list_covers v (s.1 j le_rfl).1
  have siteErr := site_cut (a := r.a) (m.2.2 2 (by decide) (by decide)) hb lp he ss.one cover K
  let err := reserve R / ((2:ℝ)^K)^4
  let A := site r.a U l
  let B := value R U (triPoint l) K
  let F := fun i => value R U (rel r.a l u i) K
  have point (i : Index r j) : A - (B-F i) ≤ ranked p U y i + err := by
    have w := window v c sm s ref ss.fit rp (by positivity) cover h x i
    have d := w.approximate m hb hp
    rw [Fintype.card_prod,Fintype.card_fin,← pow_two,Nat.cast_pow] at d
    have e : |A-B| + |ranked p U y i-F i| ≤ err :=
      (add_le_add siteErr d).trans (budget_arith ss hb)
    linarith [le_abs_self (A-B),neg_le_abs (ranked p U y i-F i)]
  have z := Finset.sum_le_sum (s := Finset.univ) (fun i _ => point i)
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,ranked_sum p U y (m.1.1 p),
    Finset.sum_const,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,nsmul_eq_mul] at z
  have card : (Fintype.card (Index r j):ℝ) = (M:ℝ)^2 := by simp [Index,M,pow_two]
  rw [card,show U p (physical p y) = _ from zero_actual r j p y] at z
  rw [penalty_eq h b c.1 lp tiny m.1 he (by linarith [sm.2.1]) ss cover]
  exact z.trans (add_le_add le_rfl ss.loss)

theorem smooth_bound (v : r.a.Valid) (c : r.a.Cold) (sm : Small r.a)
    (fine : Fine r.a) (s : r.Spaced j) (t : TailSmall r.a) (ref : r.reference j p)
    (sc : Scales r.a) (input : r.Input j) (hp : r.a.minL j ≤ p.L)
    (hb : r.a.budget j ≤ 1) (e : r.site = site r.a)
    {u : Field (r.a.M j)} (h : Edges u (810*(r.a.b*Real.sqrt r.a.β))) (x : Plane)
    (card : (physical p (placeField r j p u x)).card = r.a.M j ^ 2) :
    SmoothBound r j p (physical p (placeField r j p u x)) u := by
  have l : 16*r.a.η ≤ r.spacing j := sm.2.2 _ (s.1 _ le_rfl).1
  have reg : RegularNet (net r j p u x) (r.spacing j) p.angle r.a.τ :=
    ⟨by linarith [v.2.2.1],v.2.2.2.2.2.2.1,fine.1,
      net_close c.1 v.2.2.2.2.2.2.2.1 (drift_small v sm fine s le_rfl) h x⟩
  have a := pair_bound v c sm s t ref h x reg.injective card
  have d := correction_bound v c sm s t ref sc input hp hb h x
  rw [SmoothBound,smooth_split,e,Run.smooth]
  linarith

end Orient.Evo.Low
