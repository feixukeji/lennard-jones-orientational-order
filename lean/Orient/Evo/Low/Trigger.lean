import Orient.Evo.Low.Cyclic
import Orient.Evo.Low.Support

noncomputable section
open LJ LJ.Local Set Filter
open scoped Classical ENNReal Fin.CommRing
namespace Orient.Evo.Low
open Concrete

variable {X : Patch} {a : Params} {l θ : ℝ}

lemma tolerance (a : Params) (t : 0 < a.τ) (i : ℕ) :
    a.τ/4 ≤ a.tol i ∧ a.tol i < a.tol (i+1) ∧ a.tol i ≤ a.τ/2 := by
  have e : (1:ℝ)/(i+1) ≤ 1 := div_le_self zero_le_one (by linarith [Nat.cast_nonneg (α := ℝ) i])
  have d : (1:ℝ)/((i:ℝ)+1+1) < 1/(i+1) :=
    one_div_lt_one_div_of_lt (by positivity) (by linarith)
  unfold Params.tol
  push_cast
  exact ⟨le_add_of_nonneg_right (mul_nonneg (by positivity) (sub_nonneg.mpr e)),
    add_lt_add_right (mul_lt_mul_of_pos_left (sub_lt_sub_left d _) (by positivity)) _,
    by nlinarith [show 0 ≤ (1:ℝ)/(i+1) by positivity]⟩

lemma RegularNet.no_trigger (h : RegularNet X l θ a.τ) (i : ℕ) (v : Lattice) :
    trigger a l i (range X) (X v,∅) = 0 := by
  let T := {y : Fin 6 → Plane // Function.Injective y ∧ ∀ i, y i ∈ range X ∧ y i ≠ X v}
  let e : Fin 6 → T := fun k => ⟨spokes X v k,h.spokes_inj v k,
    fun m => ⟨⟨_,rfl⟩,h.spokes_ne v k m⟩⟩
  have inj : Function.Injective e := by
    intro k m d
    have q := congrFun (congrArg Subtype.val d) 0
    exact add_right_cancel (eu_inj (add_left_cancel (h.injective q)))
  let b := (a.tol i + a.tol (i+1))/2
  let f := fun y : T => star (range X) l (a.tol i) b 1.31 (X v) y.val
  obtain ⟨t,u,_⟩ := tolerance a h.small i
  have g : a.tol i < b := by unfold b; linarith
  have d : b ≤ 1/10 := by
    unfold b
    linarith [h.upper,(tolerance a h.small (i+1)).2.2]
  have q : ∑' y : T, f y = 6 := by
    rw [tsum_eq_sum (s := Finset.univ.image e),Finset.sum_image inj.injOn]
    · rw [Finset.sum_congr rfl (g := fun _ => (1:ℝ))
        (fun k _ => h.canonical v k t g)]
      simp
    intro y hy
    by_contra z
    obtain ⟨k,hk⟩ := h.cyclic v y.property.1 y.property.2 g d z
    exact hy (Finset.mem_image.mpr ⟨k,Finset.mem_univ _,Subtype.ext hk.symm⟩)
  rw [trigger,ite_eq_right (by simp)]
  change 1 - (∑' y : T, f y)/6 = 0
  rw [q]
  norm_num

def Fine (a : Params) :=
  a.τ ≤ 1/100 ∧ a.c ≤ 1/1000 ∧ 200000*a.b ≤ a.τ*a.η

lemma fine_event (w : Window) : ∀ᶠ a in table w, Fine a := by
  apply table_iff.mpr
  refine .of_forall fun _ => ?_
  filter_upwards [self_mem_nhdsWithin] with η hη
  change 0 < η at hη
  intro L _ Ct _ ct _
  have u := after (by decide : 9 < 26) (fun h => 200000*h 7/η)
    (by intro h j hj t; simp [Function.update_of_ne (by omega : 7 ≠ j)])
  filter_upwards [u,knobs_large (by decide : 7 < 26) 100,knobs_large (by decide : 24 < 26) 1000]
    with h d h₁ h₂
  have t : 0 < h 7 := by linarith
  have c : 0 < h 24 := by linarith
  have b : 0 < h 9 := lt_trans (by positivity) d
  refine .of_forall fun β t _ => ?_
  change (h 7)⁻¹ ≤ 1/100 ∧ (h 24)⁻¹ ≤ 1/1000 ∧ 200000*(h 9)⁻¹ ≤ (h 7)⁻¹*η
  field_simp
  refine ⟨by linarith,by linarith,?_⟩
  linarith [(div_lt_iff₀ hη).mp d]

variable {r : Run} {p : Period} {j i : ℕ}

lemma drift_small (v : r.a.Valid) (sm : Small r.a)
    (q : Fine r.a) (s : r.Spaced j) (hi : i ≤ j) :
    1620*r.a.b + |r.spacing j - r.spacing i| ≤ r.a.τ/100 * r.spacing i := by
  have t := v.2.2.2.2.2.2.1
  have b := v.2.2.2.2.2.2.2.1
  have l (k) (hk : k ≤ j) : 16*r.a.η ≤ r.spacing k := sm.2.2 _ (s.1 k hk).1
  have L : 0 < r.spacing j := by linarith [l j le_rfl,v.2.2.1]
  have h : |r.spacing i/r.spacing j-1| ≤ r.a.τ/1000 := by
    rcases hi.eq_or_lt with e|e
    · rw [e,div_self L.ne',sub_self,abs_zero]; positivity
    refine (s.2 i e).1.trans ?_
    have d := (tolerance r.a t i).2.1
    linarith [mul_le_mul_of_nonneg_right q.2.1 (sub_nonneg.mpr d.le),
      (tolerance r.a t (i+1)).2.2,(tolerance r.a t i).1]
  rw [div_sub_one L.ne',abs_div,abs_of_pos L,div_le_iff₀ L] at h
  have y : r.spacing j ≤ 2*r.spacing i := by
    linarith [(abs_le.mp h).1,mul_le_mul_of_nonneg_right q.1 L.le]
  rw [abs_sub_comm]
  linarith [mul_le_mul_of_nonneg_left y t.le,mul_le_mul_of_nonneg_left (l i hi) t.le,q.2.2]

end Orient.Evo.Low
