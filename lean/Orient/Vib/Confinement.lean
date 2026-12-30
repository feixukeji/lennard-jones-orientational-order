import Orient.Vib.Pin

/-! For finiteness at fixed volume the smallest walls suffice. The two
adjacent triangle comparisons bound a pure second difference. Periodicity
then bounds every displacement difference. No uniformity in M is needed. -/
noncomputable section
open LJ LJ.Local Finset Orient.Concrete
open scoped ENNReal
namespace Orient.Vib

private def faceTest (k : Fin 6) (b : Bool) (X : Patch) :=
  let Y := X ∘ turn k b
  let A := Y (1,0) - Y 0
  let B := Y (0,1) - Y 0
  let C := Y (-1,1) - Y 0
  columns A B - columns (B-C) B

private lemma face_mem (k : Fin 6) (b : Bool) : faceTest k b ∈ tests 1 := by
  refine List.mem_flatMap.mpr ⟨k,List.mem_finRange _,List.mem_flatMap.mpr
    ⟨b,by cases b <;> simp, List.mem_append_right _ ?_⟩⟩
  rw [ite_eq_left rfl]; exact List.mem_singleton_self _

def edge (X : Patch) (d v : Lattice) := X (v+d)-X v
def neighbor (k : Fin 6) (b : Bool) := eu (if b then k-1 else k+1) - eu k

private lemma face_first (k : Fin 6) (b : Bool) (X : Patch) :
    (faceTest k b X).1 = edge X (eu k) 0 - edge X (eu k) (neighbor k b) := by
  simp [faceTest,columns,turn,edge,neighbor,sub_eq_neg_add]

private lemma neighbor_sum (k : Fin 6) :
    neighbor k false + neighbor k true = -eu k := by revert k; decide

private lemma wall_small {x : ℝ} (h : wall x ≠ ⊤) : x < 1 := by
  unfold wall at h
  split at h
  · linarith
  split at h
  · assumption
  contradiction

variable {M : ℕ} {a : Params} {U : Correction} {l : ℝ} {n : ℕ} {u : Field M}

lemma contrast_le (hb : 0 < a.b) (ht : 0 < a.β) (hk : convexEnergy a U n l M u ≠ ⊤)
    (i : Sites M) {f : Patch → Plane × Plane} (hf : f ∈ tests 1) :
    ‖(f (periodic u i)).1‖ ≤ a.b * Real.sqrt a.β := by
  have a₁ := ENNReal.sum_ne_top.mp (ENNReal.add_ne_top.mp hk).2 i (mem_univ i)
  have a₂ := ENNReal.sum_ne_top.mp a₁ 0 (mem_range.mpr (Nat.zero_lt_succ n))
  let X := periodic u i
  have mem : frob (f X)/(a.b*Real.sqrt a.β) ∈ scaled a X 0 0 := by
    simp only [scaled,lengths,pow_zero,Real.sqrt_one,one_mul,zero_add]
    exact List.mem_map_of_mem (List.mem_map_of_mem hf)
  have v := wall_small (ne_top_of_le_ne_top a₂
    (List.le_sum_of_mem (List.mem_map_of_mem (f := wall) mem)))
  refine (Real.le_sqrt_of_sq_le (le_add_of_nonneg_right
    (sq_nonneg ‖(f X).2‖))).trans ?_
  exact ((div_lt_one (by positivity)).mp v).le

private lemma torus_apply (h : 0 < M) (u : Field M) (i : Sites M) (v : Lattice) :
    (torus h u).u ((torus h u).tr v i) = periodic u i v :=
  sub_left_inj.mp (diff_eq h u v i)

lemma periodic_comp (u : Field M) (i : Sites M) (v w : Lattice) :
    periodic u i (v+w) = periodic u ((torus ((Nat.zero_le _).trans_lt i.1.isLt) u).tr v i) w := by
  let h := (Nat.zero_le _).trans_lt i.1.isLt
  rw [← torus_apply h,Crystal.shift,torus_apply]

lemma periodic_jump (u : Field M) (i : Sites M) (v : Lattice) :
    periodic u i (M • v) = u i := by
  have h := (Nat.zero_le _).trans_lt i.1.isLt
  simp only [periodic,h,↓reduceDIte,nsmul_eq_mul]
  simp [Int.emod_eq_of_lt (by omega : 0 ≤ (i.1.val:ℤ)) (by omega : (i.1.val:ℤ) < M),
    Int.emod_eq_of_lt (by omega : 0 ≤ (i.2.val:ℤ)) (by omega : (i.2.val:ℤ) < M)]

lemma at_zero (u : Field M) (i : Sites M) : periodic u i 0 = u i := by
  simpa using periodic_jump u i 0

lemma second_bound (hb : 0 < a.b) (ht : 0 < a.β) (hk : convexEnergy a U n l M u ≠ ⊤)
    (i : Sites M) (k : Fin 6) (v : Lattice) :
    let D := edge (periodic u i) (eu k)
    ‖D (v+eu k)-D v‖ ≤ 2*(a.b * Real.sqrt a.β) := by
  let D := edge (periodic u i) (eu k)
  have z (w : Lattice) (b : Bool) :
      ‖D w-D (w+neighbor k b)‖ ≤ a.b*Real.sqrt a.β := by
    let j := (torus ((Nat.zero_le _).trans_lt i.1.isLt) u).tr w i
    have q := contrast_le hb ht hk j (face_mem k b)
    rw [face_first] at q
    have x (p : Lattice) : periodic u j p = periodic u i (w+p) := (periodic_comp _ _ _ _).symm
    simpa only [edge,x,add_zero,← add_assoc,D] using q
  have r := norm_sub_le_norm_sub_add_norm_sub (D (v+eu k)) (D (v+eu k+neighbor k false)) (D v)
  have g := z (v+eu k+neighbor k false) true
  rw [add_assoc (v+eu k),neighbor_sum,add_neg_cancel_right] at g
  exact r.trans (by rw [two_mul]; exact add_le_add (z _ false) g)

lemma along {B : ℝ} {f : Lattice → Plane} {d : Lattice}
    (h : ∀ i, ‖f (i+d)-f i‖ ≤ B) (x : Lattice) (q : ℕ) :
    ‖f (x+q • d)-f x‖ ≤ q * B := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [succ_nsmul,← add_assoc,Nat.cast_succ,add_mul,one_mul,add_comm (_*B)]
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add (h _) ih)

lemma edge_bound (hb : 0 < a.b) (ht : 0 < a.β) (hk : convexEnergy a U n l M u ≠ ⊤)
    (i : Sites M) (k : Fin 6) :
    ‖edge (periodic u i) (eu k) 0‖ ≤ M * (2*(a.b*Real.sqrt a.β)) := by
  let D := edge (periodic u i) (eu k)
  let B := 2*(a.b*Real.sqrt a.β)
  have h (v) : ‖D (v+eu k)-D v‖ ≤ B := second_bound hb ht hk i k v
  have p : 0 < (M:ℝ) := by exact_mod_cast (Nat.zero_le _).trans_lt i.1.isLt
  have z : ∑ j ∈ range M, D (j • eu k) = 0 := by
    simpa only [succ_nsmul,zero_smul,periodic_jump,at_zero,sub_self,D,edge] using
      sum_range_sub (fun j : ℕ => periodic u i (j • eu k)) M
  have w : ‖∑ j ∈ range M, (D (j • eu k)-D 0)‖ ≤ ∑ _j ∈ range M, (M:ℝ)*B := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun j hj => ?_)
    have v := along h 0 j
    rw [zero_add] at v
    exact v.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (mem_range.mp hj).le)
      (by unfold B; positivity))
  rw [sum_sub_distrib,z,zero_sub,norm_neg,sum_const,card_range,
    ← Nat.cast_smul_eq_nsmul ℝ,norm_smul,Real.norm_of_nonneg p.le,
    sum_const,card_range,nsmul_eq_mul] at w
  exact le_of_mul_le_mul_left w p

lemma diameter (hb : 0 < a.b) (ht : 0 < a.β) (hk : convexEnergy a U n l M u ≠ ⊤)
    (i j : Sites M) :
    ‖u i-u j‖ ≤ 4*M*(M*(2*(a.b*Real.sqrt a.β))) := by
  let B := M*(2*(a.b*Real.sqrt a.β))
  have bp : 0 ≤ B := by unfold B; positivity
  let h := (Nat.zero_le _).trans_lt i.1.isLt
  let o : Sites M := (⟨0,h⟩,⟨0,h⟩)
  let X := periodic u o
  have step (k : Fin 6) (v : Lattice) : ‖X (v+eu k)-X v‖ ≤ B := by
    have e := edge_bound hb ht hk ((torus h u).tr v o) k
    rw [edge,zero_add,← periodic_comp,← periodic_comp,add_zero] at e
    exact e
  have base (w : Sites M) : ‖u w-u o‖ ≤ M*B+M*B := by
    have t : X (0+w.1.val • eu 0+w.2.val • eu 1) = u w := by
      simp [X,periodic,h,o,eu,
        Int.emod_eq_of_lt (by omega : 0 ≤ (w.1.val:ℤ)) (by omega : (w.1.val:ℤ) < M),
        Int.emod_eq_of_lt (by omega : 0 ≤ (w.2.val:ℤ)) (by omega : (w.2.val:ℤ) < M)]
    have g := along (step 1) (0+w.1.val • eu 0) w.2.val
    have d := along (step 0) 0 w.1.val
    rw [t] at g
    rw [show X 0 = u o from at_zero _ _] at d
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      (add_le_add (g.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr w.2.isLt.le) bp))
        (d.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr w.1.isLt.le) bp)))
  have v := norm_sub_le_norm_sub_add_norm_sub (u i) (u o) (u j)
  rw [norm_sub_rev (u o)] at v
  change _ ≤ 4*M*B
  linarith [base i,base j]

end Orient.Vib
