import Orient.Vib.Mod.Cells
import Orient.Vib.Mod.Moment

/-! The variance proxy of a scaled wall is O(1/(βs)), including the
extra face tests at s = 1. The exponential rate is independent of the
period, mass, regularization, top bit and reference correction. -/
noncomputable section
open LJ LJ.Local Real Finset Orient.Concrete Orient.Vib.FinVol Orient.Vib.Cpl
namespace Orient.Vib.Mod

variable {M k s : ℕ} {a : Params}

lemma spoke_bound (u : Field M) (i : Sites M) (j : Fin 6) (v : Lattice) :
    ‖edge (periodic u i) (eu j) v‖^2 ≤ edges u := by
  let h := (Nat.zero_le _).trans_lt i.1.isLt
  have e := nearest_spoke (torus h u) j
  rw [Crystal.grad,tsum_fintype] at e
  simp only [diff_eq] at e
  rw [edge,periodic_comp,reindex h u i v,edges_eq h]
  exact (single_le_sum (f := fun q => ‖periodic u q (eu j)-u q‖^2)
    (fun _ _ => sq_nonneg _) (mem_univ _)).trans e

lemma face_bound (u : Field M) (i : Sites M) (j : Fin 6) (b : Bool) :
    let Y := periodic u i ∘ turn j b
    let A := Y (1,0) - Y 0
    let B := Y (0,1) - Y 0
    let C := Y (-1,1) - Y 0
    ‖four (columns A B - columns (B-C) B)‖^2 ≤ 32*edges u := by
  intro Y A B C
  have h : ‖A‖^2 ≤ edges u := by simpa [A,Y,turn,edge] using spoke_bound u i j 0
  have g : ‖B‖^2 ≤ edges u := by
    simpa [B,Y,turn,edge] using spoke_bound u i (if b then j-1 else j+1) 0
  have e : B-C = edge (periodic u i) (eu j) (turn j b (-1,1)) := by
    rw [show B-C = Y (0,1)-Y (-1,1) from sub_sub_sub_cancel_right _ _ _]
    simp [Y,edge,turn,add_comm]
  have f : ‖B-C‖^2 ≤ edges u := e ▸ spoke_bound u i j (turn j b (-1,1))
  rw [map_sub]
  exact (sub_sq _ _).trans (by linarith [columns_sq A B,columns_sq (B-C) B])

lemma test_bound (hs : 0 < s) (hm : 8*s ≤ M) (u : Field M) (i : Sites M)
    {f : Patch → Plane × Plane} (hf : f ∈ tests s) :
    ‖four (f (periodic u i))‖^2 ≤ 32*edges u/(s:ℝ)^2 := by
  simp only [tests,List.mem_flatMap,List.mem_append,List.mem_map] at hf
  obtain ⟨j,_,b,_,g⟩ := hf
  rcases g with ⟨v,_,rfl⟩|g
  · dsimp only
    rw [map_sub]
    refine (sub_sq _ _).trans ?_
    have l := grad_sq hs (by omega) u i j b 0
    have q := grad_sq (show 0 < 2*s by omega) (by omega) u i j b (-(s:ℤ) • v)
    have z : 0 ≤ edges u := edges_nn u
    have p : 8*edges u/((↑(2*s:ℕ)):ℝ)^2 ≤ 8*edges u/(s:ℝ)^2 := by
      gcongr; omega
    refine (add_le_add (mul_le_mul_of_nonneg_left l (by norm_num : (0:ℝ) ≤ 2))
      (mul_le_mul_of_nonneg_left (q.trans p) (by norm_num : (0:ℝ) ≤ 2))).trans_eq ?_
    ring
  split at g
  · rename_i e
    obtain rfl := List.mem_singleton.mp g
    subst s
    rw [Nat.cast_one,one_pow,div_one]
    exact face_bound u i j b
  contradiction

theorem wall_dual (hb : 0 < a.b) (ht : 0 < a.β) (hm : 8*2^k ≤ M)
    (u : Field M) (i : Sites M) (j : Test k) :
    ‖wallMap a i k j u‖^2 ≤ 32/(a.b^2*a.β*2^k)*edges u := by
  rw [wallMap_norm hb,div_pow,mul_pow,Real.sq_sqrt (by positivity),
    mul_pow,Real.sq_sqrt ht.le,← four_norm]
  have w := test_bound (by positivity) hm u i (List.get_mem _ j)
  rw [Nat.cast_pow,Nat.cast_ofNat] at w
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left w (by positivity))
    (by positivity)).trans_eq ?_
  field_simp

theorem wall_strength (tr : MidpointTransport) (bl : BrascampLieb) {p : ℕ} (hp : p ≠ 0) :
    ∃ A > 0, ∀ {M k : ℕ} {a : Params} {U : Correction} {x c C t : ℝ},
      Valid a U x c C M → 8*2^k ≤ M → 0 < t → ∀ n (j : Idx M k),
      Budget (measure (regularBase a U k x n) t)
        (fun z => Radial.strength (Radial.join n) ‖wallOp a j z‖ ^ p)
        (A*exp (-(c*a.b^2/9216)*a.β*2^j.2.1.val)) := by
  obtain ⟨A,hA,H⟩ := torus_moment tr bl hp
  refine ⟨A,hA,?_⟩
  intro M k a U x c C t h hm ht n j
  have q : 8*2^j.2.1.val ≤ M :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ j.2.1.isLt))).trans hm
  have hb := h.base
  have hβ := h.margin.beta
  have hc := h.forms.lo
  let b := 32/(a.b^2*a.β*2^j.2.1.val)/c
  have bp : 0 < b := by unfold b; positivity
  have eq : -(c*a.b^2/9216)*a.β*2^j.2.1.val = -1/(288*b) := by
    unfold b
    field_simp
    ring
  rw [eq]
  exact H h ht bp.le n j fun v => (wall_dual hb hβ q v j.1 j.2.2).trans_eq
    (by unfold b; field_simp)

end Orient.Vib.Mod
