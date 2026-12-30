import Orient.Swap.Loc.Gradient

/-! Linearity and cancellation of rigid motions in every physical test. -/
noncomputable section
open LJ LJ.Local Orient.Concrete
namespace Orient.Swap

variable {s : ℕ} {t : Patch → Plane × Plane} {F G : Patch}

lemma cell_linear (c : ℝ) (u : Lattice) :
    Concrete.cell (c • F + G) u = c • Concrete.cell F u + Concrete.cell G u := by
  let d := fun X : Patch => X (u+(1,0))-X u + (X (u+(1,1))-X (u+(0,1)))
  let e := fun X : Patch => X (u+(0,1))-X u + (X (u+(1,1))-X (u+(1,0)))
  have h : d (c • F+G) = c • d F + d G := by simp [d]; module
  have k : e (c • F+G) = c • e F + e G := by simp [e]; module
  change (2:ℝ)⁻¹ • columns (d (c • F+G)) (e (c • F+G)) = _
  rw [h,k,columns_add,columns_smul,smul_add,smul_comm (2:ℝ)⁻¹ c]
  rfl

lemma grad_linear (c : ℝ) (m : ℕ) (u : Lattice) :
    grad (c • F + G) m u = c • grad F m u + grad G m u := by
  simp only [grad,cell_linear,Finset.sum_add_distrib,← Finset.smul_sum,smul_add]
  rw [smul_comm _ c]

def face (F : Patch) :=
  let A := F (1,0)-F 0
  let B := F (0,1)-F 0
  let C := F (-1,1)-F 0
  columns A B - columns (B-C) B

lemma face_linear (c : ℝ) : face (c • F + G) = c • face F + face G := by
  have h (u v) : (c • F + G) u - (c • F + G) v = c • (F u-F v)+(G u-G v) := by
    simp only [Pi.add_apply,Pi.smul_apply,smul_sub]; abel
  simp only [face,sub_sub_sub_cancel_right]
  simp only [h,columns_add,columns_smul]
  rw [smul_sub]
  abel

lemma test_linear (ht : t ∈ tests s) (c : ℝ) :
    t (c • F + G) = c • t F + t G := by
  obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp ht
  obtain ⟨b,_,hb⟩ := List.mem_flatMap.mp hi
  have e : (c • F + G) ∘ turn i b = c • (F ∘ turn i b) + (G ∘ turn i b) := rfl
  rcases List.mem_append.mp hb with hd|hd
  · obtain ⟨d,_,rfl⟩ := List.mem_map.mp hd
    dsimp only
    rw [e,grad_linear,grad_linear,smul_sub]
    abel
  split at hd
  · rw [List.mem_singleton] at hd
    subst t
    exact face_linear (F := F ∘ turn i b) (G := G ∘ turn i b) c
  contradiction

def ConstantDiff (F : Patch) := ∀ v w, F (v+w)-F v = F w-F 0

lemma grad_constant (h : ConstantDiff F) (hs : 0 < s) (v : Lattice) :
    grad F s v = Concrete.cell F 0 := by
  have cell (u : Lattice) : Concrete.cell F u = Concrete.cell F 0 := by
    have b : u+(1,1) = u+(0,1)+(1,0) := by simp [Prod.ext_iff]
    have c : u+(1,1) = u+(1,0)+(0,1) := by simp [Prod.ext_iff]
    have x := h (u+(0,1)) (1,0)
    have y := h (u+(1,0)) (0,1)
    rw [← b] at x
    rw [← c] at y
    have x' := h (0,1) (1,0)
    have y' := h (1,0) (0,1)
    rw [show ((0,1):Lattice)+(1,0) = (1,1) from rfl] at x'
    rw [show ((1,0):Lattice)+(0,1) = (1,1) from rfl] at y'
    simp only [Concrete.cell,x,y,h u,zero_add,x',y']
  simp only [grad,cell,Finset.sum_const,Finset.card_range,← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul]
  rw [← pow_two,inv_mul_cancel₀ (by positivity),one_smul]

lemma test_constant (ht : t ∈ tests s) (hs : 0 < s) (h : ConstantDiff F) : t F = 0 := by
  obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp ht
  obtain ⟨b,_,hb⟩ := List.mem_flatMap.mp hi
  have dif : ConstantDiff (F ∘ turn i b) := by
    intro v w
    have add : turn i b (v+w) = turn i b v + turn i b w := by
      simp only [turn,Prod.fst_add,Prod.snd_add,add_smul]
      abel
    simp only [Function.comp_apply,add,show turn i b 0 = 0 by simp [turn]]
    exact h _ _
  rcases List.mem_append.mp hb with hd|hd
  · obtain ⟨d,_,rfl⟩ := List.mem_map.mp hd
    exact sub_eq_zero.mpr ((grad_constant dif hs 0).trans
      (grad_constant dif (by omega : 0 < 2*s) _).symm)
  split at hd
  · rw [List.mem_singleton] at hd
    subst t
    have e := dif (-1,1) (1,0)
    rw [show ((-1,1):Lattice)+(1,0) = (0,1) from rfl] at e
    dsimp only
    rw [sub_sub_sub_cancel_right,e,sub_self]
  contradiction

lemma motion_constant (R : ℕ) (l : ℝ) (p : Period) (ν : Channel) (v : Lattice) :
    ConstantDiff (fun u => motion R l p ν (v+u)) := by
  intro x y
  simp only [motion,add_zero,triPoint_add,map_add,add_sub_add_left_eq_sub]
  abel

end Orient.Swap
