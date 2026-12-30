import Orient.Vib.Mod.Cells

/-! An elementary path bound for absorbing small list Hessians.
One power of the diameter per path and two from the possible roots suffice
for global ellipticity. No non-wrapping assumption is needed here. -/
noncomputable section
open LJ hiding box
open Finset hiding box
open LJ.Local Orient.Concrete Orient.Vib.FinVol
namespace Orient.Vib.Mod

variable {N M : ℕ}

def localEdges (N : ℕ) (X : Patch) :=
  ∑ w ∈ box N, (‖edge X dx w‖^2+‖edge X dy w‖^2)

lemma segment_sq (X : Patch) (w d : Lattice) (n : ℕ)
    (hd : d = dx ∨ d = dy) (hw : ∀ j < n, w + j • d ∈ box N) :
    ‖X (w+n • d)-X w‖^2 ≤ n*localEdges N X := by
  let r := fun j : ℕ => w+j • d
  have e : ∑ j ∈ range n, edge X d (r j) = X (w+n • d)-X w := by
    simpa only [r,edge,succ_nsmul,← add_assoc,zero_smul,add_zero] using
      sum_range_sub (fun j : ℕ => X (w+j • d)) n
  have inj : Set.InjOn r ↑(range n) := by
    intro i _ j _ h
    rcases hd with rfl|rfl <;> simpa [r,dx,dy,Prod.ext_iff] using h
  rw [← e]
  refine (sum_square _ _).trans ?_
  rw [card_range]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  let T := fun w => ‖edge X dx w‖^2+‖edge X dy w‖^2
  refine le_trans (b := ∑ j ∈ range n, T (r j)) (sum_le_sum fun i _ => ?_) ?_
  · rcases hd with rfl|rfl
    · exact le_add_of_nonneg_right (sq_nonneg _)
    exact le_add_of_nonneg_left (sq_nonneg _)
  rw [← sum_image inj]
  apply sum_le_sum_of_subset_of_nonneg
  · intro p hp
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hp
    exact hw _ (mem_range.mp hj)
  exact fun _ _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)

private def corner (N : ℕ) : Lattice := (-N,-N)

lemma corner_sq (X : Patch) {v : Lattice} (hv : v ∈ box N) :
    ‖X v-X (corner N)‖^2 ≤ 8*N*localEdges N X := by
  let i := (v.1+N).toNat
  let j := (v.2+N).toNat
  let p : Lattice := (v.1,-N)
  simp only [box,mem_product,mem_Icc] at hv
  have a := segment_sq (N := N) X (corner N) dx i (Or.inl rfl) (by
    intro k hk
    simp [box,corner,dx]
    unfold i at hk; omega)
  have b := segment_sq (N := N) X p dy j (Or.inr rfl) (by
    intro k hk
    simp [box,p,dy]
    unfold j at hk; omega)
  rw [show corner N+i • dx = p by ext <;> simp [corner,p,i,dx]; omega] at a
  rw [show p+j • dy = v by ext <;> simp [p,j,dy]; omega] at b
  have t := sub_sq (X v-X p) (X (corner N)-X p)
  rw [sub_sub_sub_cancel_right,norm_sub_rev (X (corner N))] at t
  have h : (i:ℝ)+j ≤ 4*N := by exact_mod_cast (show i+j ≤ 4*N by unfold i j; omega)
  have e : 0 ≤ localEdges N X := by unfold localEdges; positivity
  linarith [mul_le_mul_of_nonneg_right h e]

lemma box_sq (X : Patch) {v w : Lattice} (hv : v ∈ box N) (hw : w ∈ box N) :
    ‖X v-X w‖^2 ≤ 32*N*localEdges N X := by
  have t := sub_sq (X v-X (corner N)) (X w-X (corner N))
  rw [sub_sub_sub_cancel_right] at t
  linarith [corner_sq X hv,corner_sq X hw]

lemma translated_sum (u : Field M) (w : Lattice) (j : Fin 6) :
    ∑ i, ‖edge (periodic u i) (eu j) w‖^2 ≤ edges u := by
  by_cases h : 0 < M
  · have v := spoke_sum h u j univ (translation h w) (translation h w).injective.injOn
    refine le_trans (le_of_eq ?_) v
    apply sum_congr rfl
    intro i _
    rw [edge,periodic_comp,reindex h u i w]
    rfl
  have e : M = 0 := by omega
  subst M; simp [edges,orbit]

lemma local_sum (u : Field M) (N : ℕ) :
    ∑ i, localEdges N (periodic u i) ≤ (2*N+1:ℝ)^2*(2*edges u) := by
  have e : (box N).card = (2*N+1)^2 := by
    rw [box,card_product,Int.card_Icc,show (↑N+1-(-(N:ℤ))).toNat = 2*N+1 by omega,pow_two]
  unfold localEdges
  rw [sum_comm]
  refine le_trans (b := ∑ _ ∈ box N, 2*edges u) (sum_le_sum fun w _ => ?_) ?_
  · rw [sum_add_distrib,two_mul]
    exact add_le_add (translated_sum u w 0) (translated_sum u w 1)
  rw [sum_const,e,nsmul_eq_mul]
  push_cast; exact le_rfl

def pathCost (R : ℝ) := 64*(2*R+1)*(4*R+3)^2

theorem list_paths {R t : ℝ} (hR : 0 ≤ R) (ht : 1 ≤ t) (u : Field M)
    (v : Sites M → Lattice) (hv : ∀ i, v i ∈ insert 0 (offsets (R*t))) :
    ∑ i, ‖relative i u (v i)‖^2 ≤ pathCost R*t^3*edges u := by
  let N := ⌈2*(R*t)⌉₊
  have tp : 0 < t := zero_lt_one.trans_le ht
  have z : (0:Lattice) ∈ box N := by simp [box]
  have w (i) : v i ∈ box N := by
    rcases mem_insert.mp (hv i) with e|e
    · rw [e]; exact z
    exact (mem_erase.mp (mem_filter.mp e).1).2
  have p (i) : ‖relative i u (v i)‖^2 ≤ 32*N*localEdges N (periodic u i) := by
    simpa only [at_zero,relative] using box_sq (periodic u i) (w i) z
  refine (sum_le_sum fun i _ => p i).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (local_sum u N) (by positivity)).trans ?_
  have a : (N:ℝ) < 2*(R*t)+1 := Nat.ceil_lt_add_one (by positivity)
  have b : (N:ℝ) ≤ (2*R+1)*t := by linarith
  have c : 2*N+1 ≤ (4*R+3)*t := by linarith
  have := edges_nn u
  calc
    _ ≤ 32*((2*R+1)*t)*(((4*R+3)*t)^2*(2*edges u)) := by gcongr
    _ = _ := by unfold pathCost; ring

end Orient.Vib.Mod
