import Order.FaceWindow

noncomputable section
open LJ hiding box
open Real Finset
namespace Orient.Rec.Fibre.Mesh
open Concrete Vib

theorem fit_edges (P : Patch) (n : ℕ) (B : Rigid.Op) :
    Mod.localEdges n (fun i => P i - B (pt i)) ≤ 2*faceSum n P (loss B) := by
  let X : Patch := fun i => P i - B (pt i)
  have step (v d : Lattice) (unit : ‖Rigid.T d‖ = 1)
      (eval : face P v (Rigid.T d) = P (v+d) - P v) :
      ‖Vib.edge X d v‖^2 ≤ loss B (face P v) := by
    have eq : Vib.edge X d v = (face P v - B) (Rigid.T d) := by
      rw [sub_apply, eval]
      simp only [Vib.edge, X, pt, Rigid.T, triPoint_add, map_add]
      abel
    rw [eq, loss]
    apply pow_le_pow_left₀ (norm_nonneg _)
    simpa only [unit, mul_one] using (face P v - B).le_opNorm (Rigid.T d)
  let point (a : ℕ × ℕ) := origin n + lo a.1 a.2
  have inj : Function.Injective point := by
    intro a b h
    have eq : lo a.1 a.2 = lo b.1 b.2 := add_left_cancel h
    simpa [lo, Prod.ext_iff] using eq
  have cover : (square (2*n+1)).image point = Concrete.box n := by
    ext v
    rw [mem_image]
    constructor
    · rintro ⟨⟨i, j⟩, m, rfl⟩
      rw [index] at m
      simp only [point, origin, lo, Concrete.box, mem_product, mem_Icc, Prod.fst_add, Prod.snd_add]
      omega
    intro m
    simp only [Concrete.box, mem_product, mem_Icc] at m
    refine ⟨((v.1+n).toNat, (v.2+n).toNat), index.mpr ⟨by omega, by omega⟩, ?_⟩
    apply Prod.ext <;> simp only [point, origin, lo, Prod.fst_add, Prod.snd_add] <;> omega
  unfold Mod.localEdges faceSum sumFaces
  rw [← cover, sum_image inj.injOn, mul_sum]
  refine sum_le_sum fun a _ => ?_
  rw [face_window]
  have dx := step (point a) Mod.dx (Rigid.unit_norm 0) (by simp [face, op_apply, Mod.dx])
  have dy := step (point a) Mod.dy (Rigid.unit_norm 1) (by simp [face, op_apply, Mod.dy])
  refine (add_le_add dx dy).trans ?_
  rw [← two_mul]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (by norm_num)

theorem fit_point (P : Patch) (n : ℕ) (B : Rigid.Op) {v : Lattice}
    (m : v ∈ Concrete.box n) :
    ‖P v - P 0 - B (pt v)‖^2 ≤ 64*n*faceSum n P (loss B) := by
  have h := Mod.box_sq (fun i => P i - B (pt i)) m (w := 0) (by simp [Concrete.box])
  rw [show pt 0 = 0 from triPoint_zero _, map_zero, sub_zero, sub_right_comm] at h
  exact h.trans ((mul_le_mul_of_nonneg_left (fit_edges P n B)
    (by positivity : 0 ≤ 32*(n:ℝ))).trans_eq (by ring))

end Orient.Rec.Fibre.Mesh
