import Orient.Couple.Cyclic

/-! A closed convex epigraph carrying the optimal pairs as supporting planes. -/
open MeasureTheory Set
open scoped RealInnerProductSpace
noncomputable section
namespace Orient.Couple
variable {d : ℕ} {P Q : Measure (Vec d)} {J : Measure (Vec d × Vec d)}

private def edge (z w : Vec d × Vec d) := ⟪w.1 - z.1,z.2⟫

private def scores {S : Set (Vec d × Vec d)} (o z : S) : Set ℝ :=
  {r | ∃ n, ∃ p : Fin (n+1) → S, p 0 = o ∧ p (Fin.last n) = z ∧
    r = ∑ i : Fin n, edge (p i.castSucc).val (p i.succ).val}

private lemma extend_score {S : Set (Vec d × Vec d)} (o z w : S) {r : ℝ}
    (hr : r ∈ scores o z) : r + edge z.val w.val ∈ scores o w := by
  obtain ⟨n,p,h₁,h₂,rfl⟩ := hr
  refine ⟨n+1, Fin.snoc p w, by simpa using h₁, Fin.snoc_last .., ?_⟩
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last, h₂, ← Fin.castSucc_succ]

private lemma scores_ne {S : Set (Vec d × Vec d)} (o z : S) : (scores o z).Nonempty := by
  have h : 0 ∈ scores o o := ⟨0, fun _ => o, rfl, rfl, by simp⟩
  exact ⟨_,extend_score o o z h⟩

private lemma scores_bdd [IsProbabilityMeasure P]
    (hp : MemLp id 2 P) (hq : MemLp id 2 Q) (hj : Coupled P Q J)
    (hopt : ∀ J', Coupled P Q J' → cost J ≤ cost J') (o z : J.support) :
    BddAbove (scores o z) := by
  refine ⟨-edge z.val o.val, ?_⟩
  rintro _ ⟨n,p,h₁,h₂,rfl⟩
  let f := fun i => (p i).val
  let σ := finRotate (n+1)
  have h := optimal_permute hp hq hj hopt f (fun i => (p i).property) σ
  have he : ∑ i, ‖(f (σ i)).1‖^2 = ∑ i, ‖(f i).1‖^2 := Equiv.sum_comp σ (fun i => ‖(f i).1‖^2)
  have hle : ∑ i, edge (f i) (f (σ i)) ≤ 0 := by
    simp only [sqCost, norm_sub_sq_real, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, ← Finset.mul_sum, he] at h
    simp only [edge, inner_sub_left, Finset.sum_sub_distrib]
    linarith
  rw [Fin.sum_univ_castSucc] at hle
  have hσ (i : Fin n) : σ i.castSucc = i.succ := finRotate_of_lt i.isLt
  simp only [f, hσ, show σ (Fin.last n) = 0 from finRotate_last, h₁,h₂] at hle
  linarith

def supports (C : Set (Vec d × ℝ)) (x y : Vec d) (r : ℝ) :=
  (x,r) ∈ C ∧ ∀ q ∈ C, r + ⟪q.1 - x, y⟫ ≤ q.2

theorem optimal_epigraph [IsProbabilityMeasure P]
    (hp : MemLp id 2 P) (hq : MemLp id 2 Q) (hj : Coupled P Q J)
    (hopt : ∀ J', Coupled P Q J' → cost J ≤ cost J') :
    ∃ C : Set (Vec d × ℝ), IsClosed C ∧ Convex ℝ C ∧
      ∀ z ∈ J.support, ∃ r, supports C z.1 z.2 r := by
  have := prob_of_coupled hj
  obtain ⟨a,ha⟩ := Measure.nonempty_support (μ := J) (by exact NeZero.ne J)
  let o : J.support := ⟨a,ha⟩
  let g := fun z => sSup (scores o z)
  have hg (z w : J.support) : g z + edge z.val w.val ≤ g w := by
    rw [← le_sub_iff_add_le]
    exact csSup_le (scores_ne _ _) fun r hr => (le_sub_iff_add_le).mpr
      (le_csSup (scores_bdd hp hq hj hopt _ _) (extend_score o z w hr))
  let C := {q : Vec d × ℝ | ∀ z : J.support, g z + ⟪q.1 - z.val.1, z.val.2⟫ ≤ q.2}
  refine ⟨C, ?_, ?_, ?_⟩
  · unfold C
    rw [ofPred_forall]
    exact isClosed_iInter fun z => isClosed_le (by fun_prop) (by fun_prop)
  · intro x hx y hy a b ha hb hab z
    have he : (a • x + b • y).1 - z.val.1 =
        a • (x.1 - z.val.1) + b • (y.1 - z.val.1) := by
      simp only [Prod.fst_add, Prod.smul_fst, smul_sub]
      rw [show a • x.1 - a • z.val.1 + (b • y.1 - b • z.val.1) =
        a • x.1 + b • y.1 - (a+b) • z.val.1 by rw [add_smul]; abel, hab, one_smul]
    rw [he, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    linarith only [mul_le_mul_of_nonneg_left (hx z) ha, mul_le_mul_of_nonneg_left (hy z) hb,
      congrArg (fun t => t * g z) hab]
  · intro z hz
    exact ⟨g ⟨z,hz⟩, fun w => hg w ⟨z,hz⟩, fun q hq => hq ⟨z,hz⟩⟩

end Orient.Couple
