import Orient.Vib.Mod.Tail

/-! Supports and incidence counts for the wall list on a periodic field.
All counts include the repetitions in the dihedral orbit. -/
noncomputable section
open LJ hiding box
open Finset hiding box
open LJ.Local Orient.Concrete Orient.Vib.FinVol
namespace Orient.Vib.Mod

variable {M k s : ℕ} {X Y : Patch}

lemma turn_box (k : Fin 6) (b : Bool) {v : Lattice} (hv : v ∈ box s) :
    turn k b v ∈ box (2*s) := by
  simp only [box,mem_product,mem_Icc] at hv
  fin_cases k <;> cases b <;>
    norm_num [turn,box,eu,Prod.smul_fst,Prod.smul_snd] <;> omega

lemma grad_congr (h : ∀ v ∈ box (2*s), X v = Y v)
    {p : ℕ} (hp : p ≤ 2*s) {v : Lattice}
    (hv : -(s:ℤ) ≤ v.1 ∧ v.1 ≤ 0 ∧ -(s:ℤ) ≤ v.2 ∧ v.2 ≤ 0) :
    grad X p v = grad Y p v := by
  unfold grad
  congr 1
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  rw [mem_range] at hi hj
  let w : Lattice := v+((i:ℤ),(j:ℤ))
  have a : w ∈ box (2*s) := by simp [box,w]; omega
  have b : w+(1,0) ∈ box (2*s) := by simp [box,w]; omega
  have c : w+(0,1) ∈ box (2*s) := by simp [box,w]; omega
  have d : w+(1,1) ∈ box (2*s) := by simp [box,w]; omega
  change Concrete.cell X w = Concrete.cell Y w
  simp only [Concrete.cell,h _ a,h _ b,h _ c,h _ d]

theorem tests_congr {f : Patch → Plane × Plane} (hf : f ∈ tests s)
    (h : ∀ v ∈ box (4*s), X v = Y v) : f X = f Y := by
  simp only [tests,List.mem_flatMap,List.mem_append,List.mem_map] at hf
  obtain ⟨j,_,b,_,g⟩ := hf
  have q (v) (hv : v ∈ box (2*s)) : X (turn j b v) = Y (turn j b v) :=
    h _ (by rw [show 4*s = 2*(2*s) by omega]; exact turn_box _ _ hv)
  rcases g with ⟨v,hv,rfl⟩|g
  · dsimp only
    have a : ∀ v ∈ box (2*s), (X ∘ turn j b) v = (Y ∘ turn j b) v := q
    rw [grad_congr a (by omega : s ≤ 2*s) (v := 0) (by simp),
      grad_congr a le_rfl]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl <;> simp
  split at g
  · rename_i hs
    obtain rfl := List.mem_singleton.mp g
    subst s
    simp only [Function.comp_apply,q (1,0) (by decide),q (0,1) (by decide),
      q (-1,1) (by decide),q 0 (by decide)]
  contradiction

def nearRoots (i : Sites M) (k : ℕ) :=
  let h := (Nat.zero_le _).trans_lt i.1.isLt
  (box (4*2^k)).image fun v => (translation h v).symm i

def incident (i : Sites M) (k : ℕ) : Finset (Idx M k) :=
  univ.filter fun p => p.1 ∈ nearRoots i p.2.1.val

lemma root_count (i : Sites M) (j : ℕ) :
    ((nearRoots i j).card:ℝ) ≤ 81*((2:ℝ)^j)^2 := by
  have q (n : ℕ) : (box n).card = (2*n+1)^2 := by
    rw [box,card_product,Int.card_Icc,show (↑n+1-(-(n:ℤ))).toNat = 2*n+1 by omega,pow_two]
  refine le_trans (Nat.cast_le.mpr (card_image_le (s := box (4*2^j)))) ?_
  rw [q]
  push_cast
  rw [show (81:ℝ) = 9^2 by norm_num,← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (by
    linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := j)]) _

lemma argument_congr (a : Params) (p : Idx M k) {u v : Field M}
    (h : ∀ i, p ∈ incident i k → u i = v i) :
    argument a p u = argument a p v := by
  have hm := (Nat.zero_le _).trans_lt p.1.1.isLt
  have e (w) (hw : w ∈ box (4*2^p.2.1.val)) : periodic u p.1 w = periodic v p.1 w := by
    rw [reindex hm,reindex hm]
    exact h _ (mem_filter.mpr ⟨mem_univ _,mem_image.mpr
      ⟨w,hw,(translation hm w).symm_apply_apply p.1⟩⟩)
  unfold argument wallMap
  rw [smul_apply,smul_apply]
  exact congrArg (fun y => _ • four y) (tests_congr (List.get_mem _ p.2.2) e)

lemma incident_sum (i : Sites M) (k : ℕ) (f : ℕ → ℝ) :
    ∑ p ∈ incident i k, f p.2.1.val =
      ∑ j ∈ range (k+1), (nearRoots i j).card * ((Fintype.card (Test j):ℝ)*f j) := by
  rw [incident,sum_filter,Fintype.sum_prod_type]
  simp_rw [Fintype.sum_sigma]
  rw [sum_comm,← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro j _
  simp only [sum_const,nsmul_eq_mul,card_univ]
  rw [← mul_sum,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_left_comm]

lemma incidence (i : Sites M) (k : ℕ) :
    ∑ p ∈ incident i k, (1/16:ℝ)^p.2.1.val ≤ 24300 := by
  rw [incident_sum i k (fun j => (1/16:ℝ)^j)]
  refine le_trans (b := ∑ j ∈ range (k+1), (81*60)*(1/4:ℝ)^j) (sum_le_sum fun j _ => ?_) ?_
  · have a : (Fintype.card (Test j):ℝ) ≤ 60 := by exact_mod_cast test_count j
    refine (mul_le_mul (root_count i j) (mul_le_mul_of_nonneg_right a (by positivity))
      (by positivity) (by positivity)).trans_eq ?_
    rw [pow_right_comm (2:ℝ) j 2,show (1/4:ℝ) = 2^2*(1/16) by norm_num,mul_pow]
    ring
  rw [← mul_sum]
  linarith [Cpl.geometric (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num) (k+1)]

end Orient.Vib.Mod
