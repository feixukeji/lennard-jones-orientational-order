import Orient.Vib.Site

/-! Tree weights depend only on the marked positions. The direction
of a derivative and the unmarked part of the list have no effect. -/
noncomputable section
open LJ Finset
open scoped Classical
namespace Orient.Vib

def markWeight {r : ℕ} (x : Fin r → Plane) :=
  ∑ f : Fin r → Fin r, if (∀ i, (i.val = 0 → f i = i) ∧ (f^[r] i).val = 0)
    then ∏ i, if i.val = 0 then (1 : ℝ) else ((1+‖x i - x (f i)‖)^6)⁻¹ else 0

lemma tree_marks {r k : ℕ} (x : Fin k → Plane) (o : Fin r → Op k) :
    tree none x o = markWeight (fun i => x (o i).1) := rfl

lemma markWeight_nn {r : ℕ} (x : Fin r → Plane) : 0 ≤ markWeight x := by
  apply sum_nonneg
  intro f _
  split
  · exact prod_nonneg fun _ _ => by split <;> positivity
  exact le_rfl

def anchored {r : ℕ} (x : Fin r → Plane) := markWeight (Fin.cons (0 : Plane) x)

lemma anchored_nn {r : ℕ} (x : Fin r → Plane) : 0 ≤ anchored x := markWeight_nn _

private lemma long_path {ι : Type} (f : ι → ι) (x : ι → Plane) (i : ι)
    (r : ℕ) {a : ℝ} (b : ∀ j, ‖x j-x (f j)‖ ≤ a) :
    ‖x i-x (f^[r] i)‖ ≤ r*a := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply',Nat.cast_succ,add_mul,one_mul]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (x (f^[r] i)) _).trans (add_le_add ih (b _))

lemma mark_edge {r : ℕ} (x : Fin (r+1) → Plane) (f : Fin (r+1) → Fin (r+1))
    (good : ∀ i, (i.val = 0 → f i = i) ∧ (f^[r+1] i).val = 0)
    {t : ℝ} (hp : 0 < t) (far : ∃ i, t ≤ ‖x i-x 0‖) :
    ∃ i ∈ univ.erase (0 : Fin (r+1)),
      ((1+‖x i-x (f i)‖)^6)⁻¹ ≤ ((t/(r+1))^6)⁻¹ := by
  obtain ⟨j,hj⟩ := far
  obtain ⟨i,_,hi⟩ := univ.exists_max_image (fun i => ‖x i-x (f i)‖) univ_nonempty
  have p := long_path f x j (r+1) (fun k => hi k (mem_univ _))
  rw [show f^[r+1] j = 0 from Fin.ext (good j).2,Nat.cast_succ] at p
  have w : t/(r+1) ≤ ‖x i-x (f i)‖ := (div_le_iff₀' (by positivity)).mpr (hj.trans p)
  refine ⟨i,mem_erase.mpr ⟨?_,mem_univ _⟩,inv_anti₀ (by positivity)
    (pow_le_pow_left₀ (by positivity) (w.trans (le_add_of_nonneg_left zero_le_one)) _)⟩
  rintro rfl
  rw [(good 0).1 rfl,sub_self,norm_zero] at w
  exact (not_le.mpr (by positivity)) w

end Orient.Vib
