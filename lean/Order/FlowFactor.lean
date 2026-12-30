import Order.FlowFactorActive
import Order.FlowFactorZero

noncomputable section
open LJ Set Filter Topology
open scoped Classical
namespace Orient.Evo.Flow
open Concrete Swap.Jet Thin

theorem flow_factor (w : Window) :
    ∀ᶠ a in table w, Numeric a → a.Valid → a.Cold → ∀ U, a.Thin U →
    ∀ j, (run a U).Input j → ∀ p : Period, a.radius j ≤ p.L → let r := run a U
    ∀ z ∈ p.domain, ∀ t ∈ Icc (0:ℝ) 1, ∀ k (x : Args k) (σ : Fin k → Bits),
      x ∈ SectorSpace.domain r p k → SectorSpace.coloured r j σ →
      ∀ i : Index, ∀ q : Sample (a.topBit j+1), ∀ l : List (Op k), legal l → l.length ≤ 7 →
      ∀ I F : Finset (Fin k), Finset.univ \ I ⊆ deletions l → F ⊆ deletions l →
      (∀ m ∈ F, outer r j p z x m) →
      let g := coeffAt r j p t x σ i z (cloud q) I
      let f := cutTerm r j p t x σ i (z,q) I F
      let W := cover r j p t z x σ l i (cloud q)
      (g x = 0 ∧ ∀ b : List (Op k), b.length ≤ 7 → ∀ B, mixed b f x B = 0) ∨
      (0 < g x ∧ ∃ J, sites p σ x (I \ J) = i.1 ∧ regional r j p z x σ I J (cloud q) ∧
        let u := changeLog r j p t σ I J F (cloud q)
        (∃ s : Set (Args k), IsOpen s ∧ x ∈ s ∧ ContDiffOn ℝ 7 g s) ∧
        (∀ᶠ y in 𝓝 x, ∀ B, f y B = g y * Real.exp (u y B)) ∧
        (∀ b : List (Op k), b.Sublist l → ∀ B, mixed b (fun y _ => g y) x B ≠ 0 →
          (∀ o ∈ b, ¬ outer r j p z x o.1 ∧ o.2 ≠ none) ∧
          ∀ D, |mixed b (fun y _ => g y) x B| * Real.exp (u x D) ≤ W)) := by
  filter_upwards [flow_far w,flow_density w,sector_evolution w,Vib.free_uniform w,Swap.local_scale w]
    with a locality density flow free sc
  intro n v c U hu j hi p hp r z hz t ht k x σ hx col i q l _ _ I F hI hF far g f W
  have η : 0 < r.a.η := v.2.2.1
  have sp := (free n v c U hu j hi).2
  have loc := locality n v c U hu j hi sp p hp z hz t ht k x σ hx col i (cloud q) I
  obtain ⟨same,_,support⟩ := loc F far
  obtain ⟨⟨K,kn,h⟩,L,nn,terms⟩ := density n v c U hu j hi p hp t ht
  by_cases off : g x = 0
  · refine Or.inl ⟨off,?_⟩
    obtain ⟨sol,strong⟩ := flow n v c U hu j hi
    obtain ⟨one,_,_,room,low⟩ := Swap.period_bounds n sc hp
    have large : 10 + a.η ≤ p.L := by
      linarith only [room,one,sc.2.1,mul_le_mul_of_nonneg_right (Swap.K_large a)
        (Nat.cast_nonneg (a.R j) : 0 ≤ (a.R j:ℝ))]
    obtain ⟨M,b⟩ := energy_estimates (r := r) (j := j) (p := p) (t := t)
      η hi hp low large sol (strong p hp) ht
    exact Factor.inactive (r := r) (j := j) (p := p) (t := t) (z := z) (x := x) (σ := σ)
      (i := i) (I := I) (F := F) (q := q) h η (central a U j p) hx col hz ht b nn terms
      (fun B => (same B).eq_of_nhds.trans off)
  right
  obtain ⟨J,sub,del,region⟩ := support off
  have pos := Factor.coeff_pos (I := I) (A := cloud q) (i := i) h hx col hz ht off
  have fit := Factor.fit_of_active (I := I) (A := cloud q) (i := i) (r := r) (j := j)
    (p := p) (t := t) (x := x) (σ := σ) (z := z) off
  refine ⟨pos,J,del,⟨sub,region⟩,?_⟩
  intro u
  refine ⟨⟨SectorSpace.domain r p k,SectorSpace.domain_open ..,hx,
    Factor.coeff_smooth h kn η hx col hz ht fit (cloud q)⟩,
    Factor.common_value (r := r) (j := j) (p := p) (t := t) (i := i) (q := q)
      h η hx col hz ht sub del same off,?_⟩
  have drop (m : Fin k) (hm : outer r j p z x m) :
      coeffAt r j p t x σ i z (cloud q) (I.erase m) =ᶠ[𝓝 x] g := by
    have e : vertex I {m} ∅ = I.erase m := by
      ext d
      simp [vertex,and_comm]
    rw [← e]
    exact (loc {m} (by simpa using hm)).1 ∅
  have inj := SectorPartials.distinct η hx
  intro b sb B on'
  have near := Factor.near_word inj drop on'
  exact ⟨near,Factor.vertex_cover inj hI hF sub del same off sb (fun o ho => (near o ho).2) B⟩

end Orient.Evo.Flow
