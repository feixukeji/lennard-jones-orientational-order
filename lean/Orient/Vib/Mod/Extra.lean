import Orient.Vib.Mod.Dual

/-! Activate only levels `k+1,...,l`. Scaling the field in the difference
of the two `active` sums preserves both translation symmetries. -/
noncomputable section
open LJ Real Finset Orient.Concrete Orient.Vib.FinVol
namespace Orient.Vib.Mod

variable {M k l : ℕ} {a : Params}

def later (M k l : ℕ) := (univ : Finset (Idx M l)).filter fun p => k < p.2.1.val

lemma later_sum (k l : ℕ) (F : Sites M → (j : ℕ) → Test j → ℝ) :
    ∑ p ∈ later M k l, F p.1 p.2.1.val p.2.2 =
      ∑ i, ∑ j ∈ Ico (k+1) (l+1), ∑ u, F i j u := by
  rw [later,sum_filter,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_sigma]
  have h : (range (l+1)).filter (fun j => k < j) = Ico (k+1) (l+1) := by
    ext j; simp; omega
  rw [← h,sum_filter,← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro j _
  change (∑ u : Test j.val, if k < j.val then F i j.val u else 0) =
    if k < j.val then ∑ u, F i j.val u else 0
  by_cases a : k < j.val <;> simp [a]

def extra (a : Params) (n k l : ℕ) (s : ℝ) (u : Field M) :=
  ∑ p ∈ later M k l, penalty (Radial.join n) (s • argument a p u)

lemma extra_eq (hb : 0 < a.b) (h : k ≤ l) (n : ℕ) (s : ℝ) (u : Field M) :
    extra a n k l s u = active a n l (s • u) - active a n k (s • u) := by
  let F := fun (i : Sites M) j z => penalty (Radial.join n) (wallMap a i j z (s • u))
  rw [extra,active_eq hb,active_eq hb,← sum_sub_distrib]
  refine Eq.trans ?_ (Eq.trans (later_sum k l F) ?_)
  · exact sum_congr rfl fun p _ => by simp only [F,map_smul,argument]
  exact sum_congr rfl fun i _ => sum_Ico_eq_sub _ (Nat.succ_le_succ h)

lemma extra_nn (a : Params) (n k l : ℕ) (s : ℝ) (u : Field M) : 0 ≤ extra a n k l s u :=
  sum_nonneg fun _ _ => Radial.nonneg (Radial.join_mem n).2 _

lemma extra_start (a : Params) (n k l : ℕ) (u : Field M) : extra a n k l 0 u = 0 := by
  refine sum_eq_zero fun p _ => ?_
  rw [zero_smul,penalty,norm_zero,Radial.cut,ite_eq_left (by linarith [(Radial.join_mem n).1]),
    Radial.flat (by norm_num)]

lemma extra_smooth (a : Params) (n k l : ℕ) (s : ℝ) :
    ContDiff ℝ 2 (extra a n k l s (M := M)) :=
  ContDiff.sum fun p _ => (penalty_smooth (Radial.join_mem n)).comp (s • argument a p).contDiff

def during (a : Params) (U : Correction) (x : ℝ) (n k l : ℕ) (s : ℝ) (u : Field M) :=
  regularBase a U k x n u * exp (-extra a n k l s u)

variable {U : Correction} {x c C : ℝ}

lemma during_left (a : Params) (U : Correction) (x : ℝ) (n k l : ℕ) :
    during a U x n k l 0 (M := M) = regularBase a U k x n := by
  funext u; simp [during,extra_start]

lemma during_right (hb : 0 < a.b) (h : k ≤ l) (U : Correction) (x : ℝ) (n : ℕ) :
    during a U x n k l 1 (M := M) = regularBase a U l x n := by
  funext u
  rw [during,regularBase,regularBase,extra_eq hb h,one_smul,← exp_add]
  congr 1
  ring

lemma Valid.during_homogeneous (p : Valid a U x c C M) (h : k ≤ l) (n : ℕ) (s : ℝ) :
    Homogeneous (during a U x n k l s (M := M)) := by
  have w := p.homogeneous k n
  have q := (extra_smooth a n k l s (M := M)).continuous
  have e : extra a n k l s (0:Field M) = 0 := by
    rw [extra_eq p.base h,smul_zero,active_zero,active_zero,sub_zero]
  refine ⟨⟨w.meas.mul q.neg.rexp.measurable,fun u => ⟨mul_nonneg (w.unit u).1 (exp_pos _).le,
    (mul_le_of_le_one_right (w.unit u).1 (exp_le_one_iff.mpr
      (neg_nonpos.mpr (extra_nn _ _ _ _ _ _)))).trans (w.unit u).2⟩,
    w.cont.mul q.continuousAt.neg.rexp,by rw [during,e,w.zero]; simp⟩,?_,?_⟩
  · intro hm v u
    have eq (j) : active a n j (s • move hm v u) = active a n j (s • u) := by
      rw [show s • move hm v u = move hm v (s • u) from rfl]
      unfold active
      simp only [shifted]
      exact Fintype.sum_equiv (translation hm v) _ _ (fun _ => rfl)
    rw [during,during,w.sites,extra_eq p.base h,extra_eq p.base h,eq,eq]
  intro u d
  have z : s • shift u d = shift (s • u) (s • d) := by ext1; simp [shift,smul_add]
  rw [during,during,w.uniform,extra_eq p.base h,extra_eq p.base h,z]
  simp only [active,periodic_shift,scaled_shift]

end Orient.Vib.Mod
