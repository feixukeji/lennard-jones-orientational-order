import Order.RawPull
import Order.CrossDecay

/-! The two unnormalised densities vanish to order eight at a collision
of an integration particle and a retained particle. No neighbourhood
of the exterior configuration is removed from the integral. -/
noncomputable section
open LJ Set Filter Topology
open scoped Classical
namespace Orient.Swap.Jet
open Concrete

variable {a : Params} {U : Correction} {j d : ℕ} {p : Period} {z : Plane}
  {C D A X : Cloud} {t : ℝ}

lemma vanishing_jet {g : Fun} (X : Cloud) (R : ℝ) (d : ℕ)
    (off : ∀ᶠ u in 𝓝 (id : Map), g u = 0) :
    Bound X 8 g (loss R d |g id| * |g id|) := by
  rw [off.self_of_nhds,abs_zero,mul_zero]
  exact (zero_bound X 8).congr (off.mono fun _ h => h.symm)

lemma interiorJets.extend (jets : interiorJets (run a U) j d p z)
    (v : a.Valid) (cold : a.Cold) (hi : (run a U).Input j) (hr : 0 < a.R j)
    (hz : z ∈ p.domain) (hx : (run a U).sectorOK j p (C ∪ D)) (dis : Disjoint C D)
    (A : Cloud) (f : (run a U).labels j C) (ht : t ∈ Icc (0:ℝ) 1) :
    let r := run a U
    let g := integrand r j p z C f.val A
    let h := raw r j p z t C D f.val A
    Bound C 8 g (loss (a.R j) d |g id| * |g id|) ∧
      Bound (C ∪ D) 8 h (loss (a.R j) d |h id| * |h id|) := by
  intro r g h
  by_cases dom : ∀ x ∈ A, x.1 ∈ p.domain
  case neg =>
    refine ⟨vanishing_jet _ _ _ (.of_forall fun u => ?_),
      vanishing_jet _ _ _ (.of_forall fun u => ?_)⟩
    · exact new_inside (U := U) (ν := moved r j p z C f.val u) A
        (fun h => dom fun x hx => (h x hx).1)
    by_contra nz
    have old := (raw_on (sector_sub hx (C := C) Finset.subset_union_left) hz nz).2.1
    exact dom fun x hx => ((moved_valid (sector_sub ‹r.sectorOK j p (C ∪ D)›
      (C := C) Finset.subset_union_left) hz old).2 x hx).1
  have near := jets.pull hx dis dom f ht v.2.2.1
  have off (u) (bad : ¬ (separated p a.η (Run.move p u C ∪ A) ∧
      Disjoint (Run.move p u C) A)) : g u = 0 ∧ h u = 0 := by
    have e : r.gamma j p (moved r j p z C f.val u) A = 0 := ite_eq_right bad
    simp only [g,h,integrand,newDensity,raw,e,mul_zero,zero_mul,and_self]
  constructor
  · apply flat_extension (Nat.cast_nonneg _)
    filter_upwards [near] with u hu
    by_cases good : separated p a.η (Run.move p u C ∪ A) ∧ Disjoint (Run.move p u C) A
    · exact .inl (hu.2 good).1
    refine .inr ⟨(off u good).1,fun o _ => ?_⟩
    obtain ⟨K,hk,m⟩ := cross_decay v cold hi hr z C D A f.val t ht u hu.1 good o
    exact ⟨K,hk,m.mono fun _ h => h.1⟩
  apply flat_extension (Nat.cast_nonneg _)
  filter_upwards [near] with u hu
  by_cases good : separated p a.η (Run.move p u C ∪ A) ∧ Disjoint (Run.move p u C) A
  · exact .inl (hu.2 good).2
  refine .inr ⟨(off u good).2,fun o _ => ?_⟩
  obtain ⟨K,hk,m⟩ := cross_decay v cold hi hr z C D A f.val t ht u hu.1 good o
  exact ⟨K,hk,m.mono fun _ h => h.2⟩

theorem interiorJets.pointwise (jets : interiorJets (run a U) j d p z)
    (v : a.Valid) (cold : a.Cold) (hi : (run a U).Input j) (hr : 0 < a.R j)
    (hz : z ∈ p.domain) : Pointwise (run a U) j d p z := by
  intro C hc f A g
  have e := (jets.extend v cold hi hr hz (D := ∅) (by simpa) (by simp) A f
    (t := 0) ⟨le_rfl,zero_le_one⟩).1
  have nn : 0 ≤ g id := density_nn A
  change Bound C 8 g (loss (a.R j) d |g id| * |g id|) at e
  rw [abs_of_nonneg nn] at e
  exact e.down.here

theorem before_division (w : Window) :
    ∀ᶠ a in table w, Numeric a → a.Valid → a.Cold → ∀ U, a.Thin U →
      ∀ j, (run a U).Input j → (run a U).Spaced j → Gates (run a U) j → ∀ d : ℕ,
        (∀ p : Period, a.radius j ≤ p.L → ∀ z ∈ p.domain, interiorJets (run a U) j d p z) →
        BeforeDivision (run a U) j d := by
  filter_upwards [normalizer_jets w,refill_scale w] with a integral rs
  intro num v cold U hu j hi sp gates d jets p hp z hz X hx D sub f
  have hr := Nat.cast_pos.mp (zero_lt_one.trans_le (rs.one num j))
  have work := jets p hp z hz
  have point := work.pointwise v cold hi hr hz
  obtain ⟨cont,b⟩ := integral num v cold U hu j hi sp gates p hp z hz d point X hx
    (X \ D) Finset.sdiff_subset f
  refine ⟨cont,fun _ => ⟨b,fun t ht A => ?_⟩⟩
  have e : X \ D ∪ D = X := Finset.sdiff_union_of_subset (Finset.mem_powerset.mp sub)
  have dis : Disjoint (X \ D) D := Finset.disjoint_left.mpr fun _ m => (Finset.mem_sdiff.mp m).2
  have h := (work.extend v cold hi hr hz (C := X \ D) (D := D) (by rwa [e]) dis A f ht).2
  rw [e] at h
  exact h.down

end Orient.Swap.Jet
