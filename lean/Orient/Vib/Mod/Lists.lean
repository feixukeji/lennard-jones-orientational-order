import Orient.Vib.Mod.Paths
import Orient.Vib.Mod.Model

/-! Absorption of the correction Hessians into the periodic pair form.
For this purpose the list bounds may lose a factor `(3/2)^k` over
the value estimate in (A.1). -/
noncomputable section
open LJ hiding phi
open Finset Filter Orient.Concrete
namespace Orient.Vib.Mod

def levels (a : Params) (M : ℕ) :=
  (range (Nat.log 2 M+1)).filter fun k => 8*listRadius a * 2^k ≤ M

def item (a : Params) (U : Correction) (x : ℝ) (k : ℕ) {M : ℕ} (i : Sites M) (u : Field M) :=
  remainder a U x k (relative i u)

def lists (a : Params) (U : Correction) (x : ℝ) {M : ℕ} (u : Field M) :=
  ∑ k ∈ levels a M, ∑ i, item a U x k i u

def ListBound (a : Params) (U : Correction) (x δ : ℝ) (M : ℕ) :=
  ∀ k ∈ levels a M, ∀ (i : Sites M) (u v : Field M),
    ∃ d ∈ insert 0 (offsets (listRadius a*2^k)),
      |D₂ (item a U x k i) u v v| ≤ δ*(3/32:ℝ)^k*‖relative i v d‖^2

variable {M : ℕ} {a : Params} {U : Correction} {x L δ : ℝ}

lemma zero_list : ListBound a 0 x δ M := by
  intro k _ i u v
  have p (A j z) : phi (0:Correction) A j z = 0 := by
    simpa using phi_sub 0 0 A j z
  have h : item a 0 x k i = fun _ => 0 := by
    funext y
    simp [item,remainder,p]
  refine ⟨0,mem_insert_self _ _,?_⟩
  rw [h]
  simp [D₂,relative,at_zero]

lemma smooth_split (a : Params) (U : Correction) (x : ℝ) (M : ℕ) :
    smoothEnergy a U x (M := M) = fun u =>
      pairs a x (M/4:ℝ) u + lists a U x u := by
  funext u
  unfold lists
  rw [sum_comm]
  simp only [smoothEnergy,pairs,levels,item,relative,sum_add_distrib]
  rfl

lemma list_sum (hr : 0 ≤ listRadius a) (hd : 0 ≤ δ) (h : ListBound a U x δ M)
    (k : ℕ) (hk : k ∈ levels a M) (u v : Field M) :
    |∑ i, D₂ (item a U x k i) u v v| ≤
      (3/4:ℝ)^k*(δ*pathCost (listRadius a)*edges v) := by
  choose d w p using fun i => h k hk i u v
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => p i).trans ?_)
  rw [← mul_sum]
  have q := list_paths hr (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)) v d w
  refine (mul_le_mul_of_nonneg_left q (by positivity)).trans_eq ?_
  rw [pow_right_comm (2:ℝ) k 3,show (3/4:ℝ) = 3/32*2^3 by norm_num,mul_pow]
  ring

lemma lists_hess (m : Margin a x) (reg : Regular a.η L U) (hr : 0 ≤ listRadius a)
    (hd : 0 ≤ δ) (h : ListBound a U x δ M) (u v : Field M) :
    |D₂ (smoothEnergy a U x) u v v - D₂ (pairs a x (M/4:ℝ)) u v v| ≤
      5*(δ*pathCost (listRadius a)*edges v) := by
  have g (k) (i : Sites M) : ContDiff ℝ 2 (item a U x k i) :=
    (correction_smooth m reg k i).of_le (by norm_num)
  have f (k) : ContDiff ℝ 2 (fun y : Field M => ∑ i, item a U x k i y) :=
    ContDiff.sum fun i _ => g k i
  have r : ContDiff ℝ 2 (lists a U x (M := M)) := ContDiff.sum fun k _ => f k
  rw [smooth_split,hess_add (pairs_smooth m _) r,add_sub_cancel_left]
  unfold lists
  rw [hess_sum _ (fun k y => ∑ i, item a U x k i y) (fun k _ => f k)]
  have e (k) := hess_sum univ (item a U x k) (fun i _ => g k i) u v
  simp_rw [e]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun k hk =>
    list_sum hr hd h k hk u v).trans ?_)
  rw [← sum_mul]
  have hp : 0 ≤ pathCost (listRadius a) := by unfold pathCost; positivity
  have := edges_nn v
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)).trans
    (Cpl.geometric (by norm_num) (by norm_num) _)

def radius (w : Window) := 10 + 10 / LJ.Exp.ell w.m w.n (right w)

lemma radius_pos (w : Window) : 0 < radius w := by
  have r : 1 < right w := (end_spec w (u := w.hi+1) (by linarith [w.hi_ge,w.he])).1
  have p := LJ.Exp.ell_pos (hn w) w.hm (zero_lt_one.trans r)
  unfold radius
  positivity

theorem uniform_forms (w : Window) :
    ∃ δ c C : ℝ, 0 < δ ∧ 0 < c ∧ 0 < C ∧ ∀ᶠ a in table w,
      ∀ U L, Regular a.η L U → ∀ x ∈ FinVol.interval a.w, ∀ M ≥ 4,
        ListBound a U x δ M → Valid a U x c C M := by
  obtain ⟨c,C,hc,hC,h⟩ := periodic_pairs w
  have r := radius_pos w
  have p : 0 < pathCost (radius w) := by unfold pathCost; positivity
  let δ := c/(10*pathCost (radius w))
  have hd : 0 < δ := by unfold δ; positivity
  refine ⟨δ,c/2,C+c/2,hd,by positivity,by positivity,?_⟩
  have z : ∀ᶠ a in table w, listRadius a = radius w ∧ 0 < a.b := by
    apply table_iff.mpr
    refine .of_forall fun _ => .of_forall fun _ => fun _ _ _ _ _ _ => ?_
    filter_upwards [knobs_large (by decide : 9 < 26) 0] with g hg
    exact .of_forall fun _ _ _ => ⟨rfl,inv_pos.mpr hg⟩
  filter_upwards [h,FinVol.domains w,z] with a hl d ha
  intro U L reg x hx M hm hlist
  have m := d.margin x hx
  have t : 1 ≤ (M/4:ℝ) := by linarith [show (4:ℝ) ≤ M by exact_mod_cast hm]
  refine ⟨m,⟨L,reg⟩,ha.2,by positivity,by positivity,fun u v => ?_⟩
  have e := lists_hess m reg (by rw [ha.1]; exact r.le) hd.le hlist u v
  rw [ha.1,show δ * pathCost (radius w) = c/10 by unfold δ; field_simp] at e
  have b := hl x hx M (by omega) _ t u v
  constructor <;> linarith only [b.1,b.2,(abs_le.mp e).1,(abs_le.mp e).2]

end Orient.Vib.Mod
