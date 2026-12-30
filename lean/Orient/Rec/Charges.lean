import Orient.Rec.Select
import Orient.Rec.Depth
import Orient.Design.Calibration

noncomputable section
open Set LJ LJ.Exp Filter Topology Orient.Concrete
open scoped Classical
namespace Orient

lemma Record.W_le (b : Record) (d : ℕ) : b.W d ≤ 2*b.Wplus d := by
  unfold W Wplus
  rw [mul_add,Finset.mul_sum]
  refine add_le_add (by linarith [Nat.cast_nonneg (α := ℝ) d]) (Finset.sum_le_sum ?_)
  intro a _
  have h := Real.log_le_sub_one_of_pos (show 0 < Real.sqrt (2^a.2) by positivity)
  rw [Real.log_sqrt (by positivity)] at h
  linarith

lemma Record.W_lower (b : Record) (d : ℕ) : d + (b.selected.card:ℝ) ≤ b.W d := by
  unfold W
  apply add_le_add_right
  simpa using Finset.sum_le_sum (s := b.selected)
    (fun a _ => le_add_of_nonneg_right (a := (1:ℝ)) (Real.log_nonneg
      (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := a.2))))

lemma Record.Wplus_lower (b : Record) (d : ℕ) : d + (b.selected.card:ℝ) ≤ b.Wplus d := by
  unfold Wplus
  apply add_le_add_right
  simpa using Finset.sum_le_sum (s := b.selected)
    (fun a _ => Real.one_le_sqrt.mpr (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := a.2)))

namespace Rec
open Concrete.Code

variable {p : Period} {X : Cloud} {r : Run} {j : ℕ} {γ : ℝ}

def geom (a : Params) :=
  (4 * ((3*a.buffer+21) * Gen.spacing a.w.m a.w.n) / a.η + 5)^2

lemma geom_eventually (w : Window) : ∀ᶠ a in table w, geom a ≤ a.geometryBound := by
  apply table_iff.mpr
  refine .of_forall fun q => .of_forall fun η L _ Ct _ ct _ => ?_
  filter_upwards [after (by decide : 15 < 26) (fun h =>
    (4 * ((3*(⌈h 1⌉₊:ℝ)+21) * Gen.spacing w.m w.n) / η + 5)^2)
    (by intro h j hj x; simp [Function.update_of_ne (by omega : 1 ≠ j)])] with h hh
  exact .of_forall fun _ _ _ => hh.le

lemma geom_bounds (hv : r.a.Valid) (sp : r.Spaced j) (hg : geom r.a ≤ r.a.geometryBound) :
    2 ≤ r.a.geometryBound ∧ (20*r.spacing j/r.a.η+5)^2 ≤ r.a.geometryBound ∧
      (4*((3*r.a.buffer+21)*r.spacing j)/r.a.η + 5)^2 ≤ r.a.geometryBound := by
  have l := (sp.1 j le_rfl).1.1
  have t := (hv.2.2.2.1.trans_le l).le
  have he : r.spacing j ≤ Gen.spacing r.a.w.m r.a.w.n := ell_le (hn _) r.a.w.hm t
  have hl : 0 < r.spacing j := ell_pos (hn _) r.a.w.hm (zero_lt_one.trans_le t)
  have he' := hl.trans_le he
  have η := hv.2.2.1
  unfold geom at hg
  have key : (4*((3*r.a.buffer+21)*r.spacing j)/r.a.η+5)^2 ≤ r.a.geometryBound :=
    le_trans (by gcongr) hg
  refine ⟨?_,?_,key⟩
  · refine le_trans ?_ key
    have : 0 ≤ 4*((3*r.a.buffer+21)*r.spacing j)/r.a.η := by positivity
    nlinarith
  refine le_trans ?_ key
  gcongr (?_ / _ + _) ^ 2
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) r.a.buffer) hl.le]

lemma fixed_count (hx : r.admissible j p X) (hη : 0 < r.a.η) :
    let d := failed p (r.spacing j) (r.a.tol j) X
    ((fixed r j p X).card:ℝ) ≤ (selections r j p X).card +
      d * (4*((3*r.a.buffer+21)*r.spacing j)/r.a.η+5)^2 := by
  intro d
  let F := failures r j p X
  let S := (X.image Prod.fst).filter fun x => ∃ z ∈ F,
    sepDist p x z ≤ (3*r.a.buffer+20)*r.spacing j
  have hF : F.card ≤ d := Finset.card_image_le
  have hS : Apart p r.a.η S id := (apart_image hx.2.2.2.2).mono (Finset.filter_subset _ _)
  have hl := spacing_pos hx
  have e : (S.card:ℝ) ≤ F.card * (4*((3*r.a.buffer+21)*r.spacing j)/r.a.η+5)^2 := by
    refine count_near hη (by positivity) hS ?_
    intro x h
    obtain ⟨z,hz,he⟩ := (Finset.mem_filter.mp h).2
    exact ⟨z,hz,he.trans_lt (by linarith)⟩
  unfold fixed
  refine (Nat.cast_le.mpr (Finset.card_union_le _ _)).trans ?_
  rw [Nat.cast_add]
  exact add_le_add (Nat.cast_le.mpr Finset.card_image_le) (e.trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hF) (sq_nonneg _)))

theorem charges (hv : r.a.Valid) (sp : r.Spaced j) (hg : geom r.a ≤ r.a.geometryBound)
    (hx : r.admissible j p X) :
    let b := encode r γ j p X
    let d := failed p (r.spacing j) (r.a.tol j) X
    b.fixed ≤ r.a.geometryBound*b.W d ∧ b.W d ≤ r.a.geometryBound*b.Wplus d ∧
    1 ≤ b.Wplus d ∧ ∀ y : b.Space, Apart p r.a.η Finset.univ y →
      b.depth p (r.spacing j) y ≤ r.a.geometryBound*(b.fixed+b.occupied p (r.a.M j)) := by
  intro b d
  obtain ⟨g,g',g''⟩ := geom_bounds hv sp hg
  have g0 : 0 ≤ r.a.geometryBound := by linarith
  have k := fixed_count hx hv.2.2.1
  have u := b.Wplus_lower d
  have s : 1 ≤ b.Wplus d := by
    suffices v : 1 ≤ d + b.selected.card by exact le_trans (by exact_mod_cast v) u
    by_contra! h
    have h1 : d = 0 := by omega
    have h2 : (selections r j p X).card = 0 := (show b.selected.card = 0 by omega)
    have h3 := Nat.cast_le (α := ℝ) |>.mpr (Finset.card_pos.mpr (fixed_nonempty hx))
    change ((fixed r j p X).card:ℝ) ≤ (selections r j p X).card + d * _ at k
    rw [h1,h2] at k
    norm_num at k h3
    exact h3.ne_empty k
  refine ⟨?_,(b.W_le d).trans (mul_le_mul_of_nonneg_right g (by linarith)),s,?_⟩
  · refine k.trans (le_trans ?_ (mul_le_mul_of_nonneg_left (b.W_lower d) g0))
    rw [mul_add,add_comm (r.a.geometryBound * (d:ℝ)),mul_comm _ (d:ℝ)]
    exact add_le_add (le_mul_of_one_le_left (by positivity) (by linarith))
      (mul_le_mul_of_nonneg_left g'' (by positivity))
  intro y hy
  refine (depth_bound (b := b) hv.2.2.1 (spacing_pos hx) hx.1 (fixed_nonempty hx) hy).trans ?_
  rw [mul_add]
  exact add_le_add (le_mul_of_one_le_left (by positivity) (by linarith))
    (mul_le_mul_of_nonneg_right g' (by positivity))

end Rec
end Orient
