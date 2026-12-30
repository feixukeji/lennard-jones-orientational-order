import Order.IdealPairs

/-! Keep both signs and the actual cutoff scale in the ranked
insertion estimate. This is the accuracy needed on a complete seam. -/
noncomputable section
open LJ LJ.Local Set Real
open scoped Classical ENNReal Fin.CommRing
namespace Orient.Evo.Low
open Concrete

def correctionRemainder (a : Params) (M : ℕ) :=
  (M:ℝ)^2 * (reserve (listRadius a)/((2:ℝ)^cut (listRadius a) M)^4)

variable {r : Run} {j : ℕ} {p : Period} [NeZero (r.a.M j)]

theorem ideal_correction (v : r.a.Valid) (c : r.a.Cold) (sm : Small r.a)
    (s : r.Spaced j) (t : TailSmall r.a) (ref : r.reference j p)
    (sc : Scales r.a) (input : r.Input j) (hp : r.a.minL j ≤ p.L)
    (hb : r.a.budget j ≤ 1) {u : Field (r.a.M j)}
    (h : Edges u (810*(r.a.b*Real.sqrt r.a.β))) (x : Plane) :
    |(r.a.M j:ℝ)^2 * site r.a (r.zeroBit j) (r.spacing j) -
      penalty r.a (r.zeroBit j) (r.spacing j) u -
      r.U j p (physical p (placeField r j p u x))| ≤ correctionRemainder r.a (r.a.M j) := by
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
  have point (i : Index r j) : |A - (B-F i) - ranked p U y i| ≤ err := by
    have w := window v c sm s ref ss.fit rp (by positivity) cover h x i
    have d := w.approximate m hb hp
    rw [Fintype.card_prod,Fintype.card_fin,← pow_two,Nat.cast_pow] at d
    have e : |A-B| + |ranked p U y i-F i| ≤ err :=
      (add_le_add siteErr d).trans (budget_arith ss hb)
    rw [show A - (B-F i) - ranked p U y i = (A-B)-(ranked p U y i-F i) by ring]
    exact (abs_sub _ _).trans e
  have z := (Finset.abs_sum_le_sum_abs (s := Finset.univ)
    (fun i => A - (B-F i) - ranked p U y i)).trans (Finset.sum_le_sum fun i _ => point i)
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,ranked_sum p U y (m.1.1 p),
    Finset.sum_const,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,nsmul_eq_mul] at z
  have card : (Fintype.card (Index r j):ℝ) = (M:ℝ)^2 := by simp [Index,M,pow_two]
  rw [card,show U p (physical p y) = _ from zero_actual r j p y] at z
  rw [penalty_eq h b c.1 lp tiny m.1 he (by linarith [sm.2.1]) ss cover]
  exact z

def seamError (a : Params) (M : ℕ) :=
  a.β*(M:ℝ)^2*pairRemainder a M + correctionRemainder a M

theorem ideal_smooth (v : r.a.Valid) (c : r.a.Cold) (sm : Small r.a)
    (fine : Fine r.a) (s : r.Spaced j) (t : TailSmall r.a) (ref : r.reference j p)
    (sc : Scales r.a) (input : r.Input j) (hp : r.a.minL j ≤ p.L)
    (hb : r.a.budget j ≤ 1) (e : r.site = site r.a)
    {u : Field (r.a.M j)} (h : Edges u (810*(r.a.b*Real.sqrt r.a.β))) (x : Plane)
    (card : (physical p (placeField r j p u x)).card = r.a.M j ^ 2) :
    |(r.a.M j:ℝ)^2 * (-r.a.β*LJ.Exp.eT r.a.w.m r.a.w.n (r.tRef j) +
        r.site (r.zeroBit j) (r.spacing j)) -
      smoothEnergy r.a (r.zeroBit j) (r.spacing j) u -
      r.smooth j p (physical p (placeField r j p u x))| ≤ seamError r.a (r.a.M j) := by
  have l : 16*r.a.η ≤ r.spacing j := sm.2.2 _ (s.1 _ le_rfl).1
  have reg : RegularNet (net r j p u x) (r.spacing j) p.angle r.a.τ :=
    ⟨by linarith [v.2.2.1],v.2.2.2.2.2.2.1,fine.1,
      net_close c.1 v.2.2.2.2.2.2.2.1 (drift_small v sm fine s le_rfl) h x⟩
  have a := ideal_pairs v c sm s t ref h x reg.injective card
  have d := ideal_correction v c sm s t ref sc input hp hb h x
  rw [smooth_split,e,Run.smooth,abs_le,seamError]
  constructor <;> linarith only [(abs_le.mp a).1,(abs_le.mp a).2,(abs_le.mp d).1,(abs_le.mp d).2]

end Orient.Evo.Low
