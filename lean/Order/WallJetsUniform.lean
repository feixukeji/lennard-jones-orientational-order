import Order.WallJetsBounds

noncomputable section
open Set Filter Real Topology
open scoped Classical ContDiff
namespace Orient.Swap.Jet.WallJets

variable {f : ℝ → ℝ}

private def OnSet (f : ℝ → ℝ) (i : ℕ) (s : Set ℝ) :=
  ∃ (K : ℝ) (m : ℕ), 0 ≤ K ∧
    ∀ y ∈ s, |iteratedDeriv i f y| ≤ K * scale (f y) ^ m * f y

private lemma compact_bound {s : Set ℝ} (hs : IsCompact s) (hf : ∀ x, Relative x f)
    (i : ℕ) (hi : i ≤ 8) : OnSet f i s := by
  refine hs.induction_on (p := OnSet f i) ⟨0,0,le_rfl,by simp⟩ ?_ ?_ ?_
  · rintro u v sub ⟨K,m,k,h⟩
    exact ⟨K,m,k,fun y hy => h y (sub hy)⟩
  · rintro u v ⟨K,m,k,h⟩ ⟨L,n,l,g⟩
    refine ⟨max K L,max m n,k.trans (le_max_left _ _),fun y hy => ?_⟩
    have p := (hf y).nn.self_of_nhds
    rcases hy with hu|hv
    · exact (h y hu).trans (increase k (le_max_left _ _) (le_max_left _ _) p)
    exact (g y hv).trans (increase l (le_max_right _ _) (le_max_right _ _) p)
  intro x _
  obtain ⟨K,m,k,h⟩ := (hf x).bound i hi
  exact ⟨_,mem_nhdsWithin_of_mem_nhds h,K,m,k,fun _ hy => hy⟩

lemma uniform (hf : ∀ x, Relative x f)
    (flat : ∀ x ∉ Icc (1/2:ℝ) 1, ∃ c : ℝ, f =ᶠ[𝓝 x] fun _ => c) :
    ∃ (K : ℝ) (m : ℕ), 1 ≤ K ∧ ∀ i : ℕ, i ≤ 8 → ∀ x,
      |iteratedDeriv i f x| ≤ K * scale (f x) ^ m * f x := by
  have each (i : Fin 9) : OnSet f i.val (Icc (1/2:ℝ) 1) :=
    compact_bound isCompact_Icc hf _ (by omega)
  unfold OnSet at each
  choose k m nn b using each
  obtain ⟨K,hK⟩ := Finite.exists_le k
  obtain ⟨M,hM⟩ := Finite.exists_le m
  refine ⟨max 1 K,M,le_max_left _ _,fun i hi x => ?_⟩
  have p := (hf x).nn.self_of_nhds
  by_cases inside : x ∈ Icc (1/2:ℝ) 1
  · let j : Fin 9 := ⟨i,by omega⟩
    exact (b j x inside).trans (increase (nn j) ((hK j).trans (le_max_right _ _)) (hM j) p)
  have large : 1 ≤ max 1 K * scale (f x)^M :=
    one_le_mul_of_one_le_of_one_le (le_max_left _ _) (one_le_pow₀ (one_scale _))
  refine le_trans ?_ (le_mul_of_one_le_left p large)
  by_cases z : i = 0
  · rw [z,iteratedDeriv_zero,abs_of_nonneg p]
  obtain ⟨c,e⟩ := flat x inside
  rw [e.iteratedDeriv_eq,iteratedDeriv_const,ite_eq_right z,abs_zero]
  exact p

lemma smooth (hf : ∀ x, Relative x f) : ContDiff ℝ 8 f :=
  contDiff_iff_contDiffAt.mpr fun x => (hf x).smooth.of_le (by norm_num)

end Orient.Swap.Jet.WallJets
