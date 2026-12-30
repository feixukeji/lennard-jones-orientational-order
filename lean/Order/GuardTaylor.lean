import Order.DifferenceJet
import Order.SmallOffset

/-! The Taylor estimate needed for the expectation of a correction
list. For a large change of reference the segment need not be separated;
then only the two values and the derivative at the first endpoint enter. -/
noncomputable section
open LJ Real Finset Filter Topology
open scoped Classical
namespace Orient.Vib.Mod
open Concrete

lemma apart_along {z u : Patch} {l η D : ℝ} {S : Finset Lattice}
    (he : 0 < η) (sep : Apart (l+η) z S) (speed : ∀ i ∈ S, ‖u i‖ ≤ D)
    (small : D ≤ η/4) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : Apart l (z+t • u) S := by
  have step (i) (hi : i ∈ S) : ‖t • u i‖ ≤ D := by
    rw [norm_smul,Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans (speed i hi)
  intro i hi j hj ne
  have shift := (norm_sub_le _ _).trans (add_le_add (step i hi) (step j hj))
  have h := norm_sub_le ((z i-z j)+(t • u i-t • u j)) (t • u i-t • u j)
  rw [add_sub_cancel_right] at h
  simp only [Pi.add_apply,Pi.smul_apply,add_sub_add_comm]
  linarith only [h,shift,small,he,sep i hi j hj ne]

variable {a : Params} {l L : ℝ} {U : Correction} {V : Finset Lattice} {z q u v : Patch}

lemma listDrift_add (mar : Margin a l) (reg : Regular a.η L U) (nz : 0 ∉ V)
    (sep : Apart l z (insert 0 V)) (hz : z 0 = 0) (hq : q 0 = 0)
    (hu : u 0 = 0) (hv : v 0 = 0) (k : ℕ) :
    listDrift a U V k z q u v =
      listDrift a U V k z q u 0 + listDrift a U V k z q 0 v := by
  let F (x : ℝ × ℝ) := listDifference a U V k (z+x.1 • u) (q+x.2 • v)
  have sm : ContDiffAt ℝ 2 F 0 :=
    (difference_smooth (x := (0 : ℝ × ℝ)) (z := fun x => z+x.1 • u) (q := fun x => q+x.2 • v)
      mar reg nz (by simpa using sep) (by simp [hz,hu]) (by simp [hq,hv])
      (fun _ => contDiffAt_const.add (contDiffAt_fst.smul contDiffAt_const))
      (fun _ => contDiffAt_const.add (contDiffAt_snd.smul contDiffAt_const)) k).of_le (by norm_num)
  have eq (b c : ℝ) : listDrift a U V k z q (b • u) (c • v) = fderiv ℝ F 0 (b,c) := by
    simpa only [listDrift,F,zero_add,Prod.smul_fst,Prod.smul_snd,smul_smul,smul_eq_mul]
      using (Line.along sm (b,c)).first.deriv
  have x := eq 1 1
  have y := eq 1 0
  have w := eq 0 1
  simp only [one_smul,zero_smul] at x y w
  rw [x,y,w,← map_add]
  simp

theorem difference_taylor {η τ B : ℝ} (he : 0 < η) (ht : 0 < τ) (hb : 0 ≤ B) :
    ∃ A ≥ (1:ℝ), ∀ {a : Params} {l L δ : ℝ} {U : Correction},
      Margin a l → a.η = η → a.pairTol = τ → 1 ≤ a.β →
      Regular a.η L U → PlaneNorm a.η U δ → 0 ≤ δ →
      ∀ (k : ℕ) (z q u v : Patch) (D : ℝ), let V := offsets (B*2^k)
      z 0 = 0 → q 0 = 0 → u 0 = 0 → v 0 = 0 → Apart (l+η) z (insert 0 V) →
      Apart l (z+u) (insert 0 V) → 0 ≤ D →
      (∀ i ∈ insert 0 V, ‖u i‖ ≤ D) → (∀ i ∈ insert 0 V, ‖v i‖ ≤ D) →
      |listDifference a U V k (z+u) (q+v) - listDifference a U V k z q -
        listDrift a U V k z q u v| ≤ A*δ*(4/63:ℝ)^k*D^2 := by
  obtain ⟨C,hc,line⟩ := difference_line he ht hb
  let H := 1+2*(4/η)^2+4/η
  have big : 1 ≤ H := by unfold H; linarith [sq_nonneg (4/η),show 0 < 4/η by positivity]
  refine ⟨H*C,one_le_mul_of_one_le_of_one_le big hc,?_⟩
  intro a l L δ U mar eta tol hβ reg norm hd k z q u v D V hz hq hu hv sep last dp du dv
  let F (t : ℝ) := listDifference a U V k (z+t • u) (q+t • v)
  let P := C*δ*(4/63:ℝ)^k
  have pp : 0 ≤ P := by have := zero_le_one.trans hc; unfold P; positivity
  have step := line mar eta tol hβ reg norm hd k
  rw [show H*C*δ*(4/63:ℝ)^k = H*P by unfold P; ring]
  rcases le_or_gt D (η/4) with small|large
  · have x : F 1 = listDifference a U V k (z+u) (q+v) := by simp [F]
    have y : F 0 = listDifference a U V k z q := by simp [F]
    rw [← x,← y]
    refine le_trans (line_remainder (F := F) (B := P*D^2) ?_)
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left pp big) (sq_nonneg _))
    intro t ht
    obtain ⟨e,jet,_,_,b⟩ := step (z+t • u) (q+t • v) u v D (by simp [hz,hu])
      (by simp [hq,hv]) hu hv (apart_along he sep du small t ht) dp du dv
    exact ⟨_,e,jet.congr (.of_forall fun s => by simp only [F,V,add_smul,add_assoc]),b⟩
  have first : Apart l z (insert 0 V) := fun i hi j hj ne =>
    (lt_add_of_pos_right _ he).trans (sep i hi j hj ne)
  obtain ⟨_,_,val,f,_⟩ := step z q u v D hz hq hu hv first dp du dv
  obtain ⟨_,_,val',_⟩ := step (z+u) (q+v) u v D (by simp [hz,hu]) (by simp [hq,hv])
    hu hv last dp du dv
  exact coarse_offset he pp large val' val f

end Orient.Vib.Mod
