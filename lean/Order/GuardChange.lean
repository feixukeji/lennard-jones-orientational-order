import Order.DifferenceJet

noncomputable section
open LJ Real Filter Topology Finset
open scoped Classical
namespace Orient.Vib.Mod
open Concrete

theorem difference_change {η τ B : ℝ} (he : 0 < η) (ht : 0 < τ) (hb : 0 ≤ B) :
    ∃ A ≥ (1:ℝ), ∀ {a : Params} {l L δ : ℝ} {U : Correction},
      Margin a l → a.η = η → a.pairTol = τ → 1 ≤ a.β →
      Regular a.η L U → PlaneNorm a.η U δ → 0 ≤ δ →
      ∀ (k : ℕ) (z q u v h g : Patch) (D H : ℝ), let V := offsets (B*2^k)
      z 0 = 0 → q 0 = 0 → u 0 = 0 → v 0 = 0 → h 0 = 0 → g 0 = 0 →
      (∀ t ∈ Set.Icc (0:ℝ) 1, Apart l (z+t • u) (insert 0 V)) →
      0 < D → 0 < H →
      (∀ i ∈ insert 0 V, ‖u i‖ ≤ D) → (∀ i ∈ insert 0 V, ‖v i‖ ≤ D) →
      (∀ i ∈ insert 0 V, ‖h i‖ ≤ H) → (∀ i ∈ insert 0 V, ‖g i‖ ≤ H) →
      |listDrift a U V k (z+u) (q+v) h g - listDrift a U V k z q h g| ≤
        2*(A*δ*(4/63:ℝ)^k)*D*H := by
  obtain ⟨A,ha,jet⟩ := difference_line he ht hb
  refine ⟨A,ha,?_⟩
  intro a l L δ U mar eta tol hβ reg norm hd k z q u v h g D H V hz hq hu hv hh hg
    sep dp hp du dv dh dg
  let Z (x : ℝ × ℝ) := z+x.1 • u+x.2 • h
  let Q (x : ℝ × ℝ) := q+x.1 • v+x.2 • g
  let F (x : ℝ × ℝ) := listDifference a U V k (Z x) (Q x)
  have nz : 0 ∉ V := by simp [V,offsets_iff]
  have sm (t : ℝ) (mem : t ∈ Set.Icc (0:ℝ) 1) : ContDiffAt ℝ 2 F (t,0) := by
    refine (difference_smooth (x := (t,(0:ℝ))) (z := Z) (q := Q) mar reg nz
      ?_ ?_ ?_ ?_ ?_ k).of_le (by norm_num)
    · simpa only [Z,zero_smul,add_zero] using sep t mem
    · intro x; simp [Z,hz,hu,hh]
    · intro x; simp [Q,hq,hv,hg]
    all_goals
      intro i
      simp only [Z,Q,Pi.add_apply,Pi.smul_apply]
      exact (contDiffAt_const.add (contDiffAt_fst.smul contDiffAt_const)).add
        (contDiffAt_snd.smul contDiffAt_const)
  have diag (t : ℝ) (mem : t ∈ Set.Icc (0:ℝ) 1) (p : ℝ × ℝ) :
      |D₂ F (t,0) p p| ≤ A*δ*(4/63:ℝ)^k*(|p.1| *D+|p.2| *H)^2 := by
    let R := |p.1| *D+|p.2| *H
    have speed (w r : Patch) (bw : ∀ i ∈ insert 0 V, ‖w i‖ ≤ D)
        (br : ∀ i ∈ insert 0 V, ‖r i‖ ≤ H) (i) (hi : i ∈ insert 0 V) :
        ‖(p.1 • w+p.2 • r) i‖ ≤ R := by
      simp only [Pi.add_apply,Pi.smul_apply]
      refine (norm_add_le _ _).trans ?_
      simp only [norm_smul,Real.norm_eq_abs]
      exact add_le_add (mul_le_mul_of_nonneg_left (bw i hi) (abs_nonneg _))
        (mul_le_mul_of_nonneg_left (br i hi) (abs_nonneg _))
    obtain ⟨e,line,_,_,bound⟩ := jet mar eta tol hβ reg norm hd k (z+t • u) (q+t • v)
      (p.1 • u+p.2 • h) (p.1 • v+p.2 • g) R (by simp [hz,hu]) (by simp [hq,hv])
      (by simp [hu,hh]) (by simp [hv,hg]) (sep t mem) (by unfold R; positivity)
      (speed u h du dh) (speed v g dv dg)
    have same (s : ℝ) : F ((t,0)+s • p) = listDifference a U V k
        (z+t • u+s • (p.1 • u+p.2 • h)) (q+t • v+s • (p.1 • v+p.2 • g)) := by
      simp only [F,Z,Q,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,zero_add,
        smul_eq_mul,add_smul,smul_add,smul_smul,add_assoc]
    rw [(Line.along (sm t mem) p).second.unique (line.congr (.of_forall same)).second]
    exact bound
  have nn : 0 ≤ A*δ*(4/63:ℝ)^k := mul_nonneg (mul_nonneg (zero_le_one.trans ha) hd)
    (by positivity)
  simpa only [F,Z,Q,one_smul,zero_smul,add_zero,listDrift] using response_change nn dp hp sm diag

end Orient.Vib.Mod
