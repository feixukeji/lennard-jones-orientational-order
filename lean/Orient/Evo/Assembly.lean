import Orient.Evo.Flow
import Orient.Evo.Volume
import Orient.Design.Closure

noncomputable section
open LJ LJ.Local Set Filter Topology MeasureTheory
open scoped Classical ENNReal
namespace Orient.Evo
open Concrete

lemma advance_exhausts (r : Run) (j : ℕ) {t : ℝ} (ht : t ≠ 0) :
    Exhausts (advance r j t) := by
  let V := if h : ∃ f, solves r j f then h.choose else fun _ => r.U j
  intro X
  let Y := keepBits (r.a.topBit j) X
  let f := fun n => V t (exhaustion n) (Run.move (exhaustion n) id Y)
  have e : f =ᶠ[atTop] fun n => value (advance r j t) (exhaustion n) X := by
    filter_upwards [large_period (r.a.radius j)] with n hn
    have eq : Run.move (exhaustion n) id Y =
        keepBits (r.a.topBit j) (Run.move (exhaustion n) id X) := by
      simp only [Y,Run.move,keepBits,Finset.image_image]; rfl
    simp only [value,f,advance,ht,hn,↓reduceIte,eq,V]
  have a : advance r j t none X = limUnder atTop f := by
    simp only [advance,ht,↓reduceIte]; rfl
  rw [a,limUnder,limUnder,Filter.map_congr e]

lemma empty_rate (r : Run) (j : ℕ) (p : Period) (t : ℝ) (V : Correction) :
    rate r j p ∅ t V = 0 := by
  have h (z) : r.incoming j p z t ∅ [] V = 0 := by
    simp [Run.incoming]
    exact fun a ha => (no_labels r.a j).false ⟨a,ha⟩ |>.elim
  simp [rate,h]

lemma empty_solution {r : Run} {j : ℕ} {V : ℝ → Correction} (v : solves r j V)
    (z : ∀ p, r.U j p ∅ = 0) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (p : Period)
    (hp : r.a.radius j ≤ p.L) : V t p ∅ = 0 := by
  have d (s) (hs : s ∈ Icc (0:ℝ) 1) : HasDerivWithinAt (fun u => V u p ∅) 0 (Icc 0 1) s := by
    nth_rw 1 [← empty_rate r j p s (V s)]
    exact (v.2 p hp).2.2 s hs ∅ (by simp [Run.sectorOK,separated])
  have h := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun _ => (0:ℝ)) d (C := 0) (by simp) (left_mem_Icc.mpr zero_le_one) ht
  simpa [v.1,z] using h

lemma advance_empty {r : Run} {j : ℕ} (z : ∀ p, r.U j p ∅ = 0)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (p : Option Period) : advance r j t p ∅ = 0 := by
  by_cases e : t = 0
  · simp [e,advance,z]
  let V := if h : ∃ f, solves r j f then h.choose else fun _ => r.U j
  have g (q : Period) (h : r.a.radius j ≤ q.L) : V t q ∅ = 0 := by
    unfold V
    split
    · rename_i ex; exact empty_solution ex.choose_spec z ht q h
    · exact z _
  cases p with
  | some p =>
    by_cases hp : r.a.radius j ≤ p.L
    · simpa only [advance,e,↓reduceIte,hp,keepBits,Finset.image_empty] using g p hp
    · simp [advance,e,hp,z,keepBits]
  | none =>
    simp only [advance,e,↓reduceIte,keepBits,Run.move,Finset.image_empty]
    apply Tendsto.limUnder_eq
    exact tendsto_const_nhds.congr' ((large_period (r.a.radius j)).mono fun _ hn => (g _ hn).symm)

/-- It suffices to supply the estimates on the finite periods, before
constructing any derivatives or proving any symmetries in the plane. -/
structure FiniteBounds (r : Run) (j : ℕ) (V : Correction) : Prop where
  first : opBound r.a.η (r.a.radius j) (V-r.U j) 1 (r.a.C*r.a.δ j*r.B₀ j) false
  total : ∀ k : ℕ, 2 ≤ k → k ≤ 7 → opBound r.a.η (r.a.radius j) V k
      (r.size j k + r.grow j k) false
  inc : ∀ k : ℕ, 2 ≤ k → k ≤ 6 → opBound r.a.η (r.a.radius j) (V-r.U j) k (r.grow j k) false
  insert : InsertComparison r.a.η (r.a.radius j) V
  compare : FirstComparison r.a.η (r.a.radius j) V ((1+r.vol j)*Real.exp
      (r.a.C*r.a.δ j*r.B₀ j^2*(r.a.R j : ℝ)^8)-1)

private lemma regularize {η L : ℝ} {V : Correction}
    (z : ∀ p, V p ∅ = 0)
    (s : ∀ p : Period, L ≤ p.L → ∀ k (x : Sector k) (σ : Fin k → Bits),
      (∀ i j, i ≠ j → η < sepDist p (x i) (x j)) →
      ContDiffAt ℝ 7 (fun y => sector p V σ y Finset.univ) x) :
    Regular η L (fun p X => if p.isSome then V p X else 0) := by
  refine ⟨by simp [z],fun _ _ _ => rfl,?_⟩
  rintro (_|p) h k x σ sep
  · exact contDiffAt_const
  · exact s p (h p rfl) k x σ sep

variable {a : Params} {U : Correction} {j : ℕ}

theorem propagated (v : a.Valid) (c : a.Cold) (ha : Numeric a) (hu : a.Thin U)
    (input : (run a U).Input j) (lo : a.minL j ≤ a.radius j) (hi : (run a U).Inflow j)
    (ex : ∃ V, solves (run a U) j V)
    (h : ∀ t ∈ Icc (0:ℝ) 1, FiniteBounds (run a U) j ((run a U).flow j t)) :
    (run a U).Propagated j := by
  let r := run a U
  obtain ⟨reg,vol,op⟩ := input.1 j le_rfl
  have old : Regular a.η (a.radius j) (r.U j) :=
    ⟨reg.1,reg.2.1,fun p hp => reg.2.2 p (fun q hq => lo.trans (hp q hq))⟩
  have start (k) (h₁ : 1 ≤ k) (h₂ : k ≤ 7) :
      opBound r.a.η (r.a.radius j) (r.U j) k (r.size j k) false := by
    rintro (_|p) hp
    · contradiction
    · exact op k h₁ h₂ p (lo.trans hp)
  obtain ⟨e₀,e₁⟩ := endpoints_flow a U j
  refine ⟨e₀,e₁,(fun p hp => vol p (lo.trans hp)),start,fun t ht => ?_⟩
  let V := r.flow j t
  have b : FiniteBounds r j V := h t ht
  have z : ∀ p, V p ∅ = 0 := advance_empty (r := past a U j) (j := j) reg.1 ht
  have s := fun (p : Period) (hp : a.radius j ≤ p.L) k (x : Sector k) σ hs =>
    torus_smooth hu v.2.2.2.2.2.2.2.2.2.2.2.2.1 ex ht hp x σ hs
  let W : Correction := fun p X => if p.isSome then V p X else 0
  have w : Regular a.η (a.radius j) W := regularize z s
  have w₁ : opBound a.η (a.radius j) (W-r.U j) 1 (r.a.C*r.a.δ j*r.B₀ j) false := by
    rintro (_|p) hp
    · contradiction
    · exact b.first p hp
  have fst := first_total old w (start 1 le_rfl (by decide)) w₁
  have jets : UniformJets a.η V := by
    have u := uniform_jets w fun k hk hk' => by
      by_cases e : k = 1
      · subst k; exact ⟨_,fst⟩
      refine ⟨r.size j k + r.grow j k,?_⟩
      rintro (_|p) hp
      · contradiction
      · exact b.total _ (by omega) hk' p hp
    obtain ⟨B,L,hB,u⟩ := u
    exact ⟨B,L,hB,fun p hp => u p hp⟩
  refine ⟨?_,fun _ hp _ hx => flow_sector ha c hi ex ht hp hx,b.first,b.total,b.inc,?_⟩
  · by_cases e : t = 0
    · rw [e,e₀]; exact old
    have lim : Exhausts V := advance_exhausts (past a U j) j e
    have val := values b.insert lim z
    refine ⟨z,fun _ hx f => invariant b.insert lim z hx f,?_⟩
    rintro (_|p) hp k x σ hs
    · exact plane_smooth jets val x σ hs
    · exact s p (hp p rfl) k x σ hs
  · apply volume_limit _ jets b.compare
    by_cases e : t = 0
    · change Values a.η ((run a U).flow j t)
      rw [e,e₀]
      exact Concrete.values reg vol
    exact values b.insert (advance_exhausts (past a U j) j e) z

end Orient.Evo
