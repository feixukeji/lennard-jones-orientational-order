import Order.FlowLocalDensity

noncomputable section
open LJ Set Filter Topology
open scoped Classical
namespace Orient.Evo
open Concrete

namespace FlowLocal

-- The patch is known to be a label only on the first exterior. The same
-- wrapped function occurs in both coefficients, even before proving that
-- a nonzero term supplies a label on the second exterior.
lemma Pair.coeff {a : Params} {U : Correction} {j : ℕ} {p : Period} {z : Plane}
    {C E D : Cloud} {f : Patch} (h : Pair a j p z C E) (q : Data a U j p)
    (dom : ∀ x ∈ D, x.1 ∈ p.domain) (hf : f ∈ (run a U).labels j C) (A : Cloud) (t : ℝ) :
    let r := run a U
    r.coeff j p z t C D f A id = r.coeff j p z t E D f A id ∧
    (r.coeff j p z t C D f A id ≠ 0 →
      f ∈ r.labels j E ∧ Collar a j p z f ∧ Near a j p z (A ∪ D)) := by
  intro r
  have lab : (fun i => if i ∈ r.band j then p.wrap (id (f i)) else 0) = f := by
    funext i
    by_cases hi : i ∈ r.band j
    · obtain ⟨x,hx,e⟩ := hf.2.1 i hi
      rw [ite_eq_left hi,id_eq,e,Swap.wrap_id (h.left.dom x hx)]
    rw [ite_eq_right hi,hf.2.2 i hi]
  have poly : r.polygon j p (z,E,f) = r.polygon j p (z,C,f) := rfl
  have old : r.old j p (z,E,f) A = r.old j p (z,C,f) A := (h.old q A f).symm
  have fill : r.refill j p (z,E,f) D = r.refill j p (z,C,f) D := (h.refill q D f).symm
  simp only [Run.coeff,Swap.move_id h.left.dom,Swap.move_id h.right.dom,Swap.move_id dom,
    lab,poly,old,fill]
  by_cases oa : r.old j p (z,C,f) A = 0
  · simp [oa]
  by_cases fd : r.refill j p (z,C,f) D = 0
  · simp [fd]
  change Concrete.old a r.spacing j p (z,C,f) A ≠ 0 at oa
  have sa := q.selected (show Concrete.weight a r.spacing j p (z,C,f) A true ≠ 0 from
    (div_ne_zero_iff.mp oa).1)
  have sd := q.selected (show Concrete.weight a r.spacing j p (z,C,f) D false ≠ 0 from fd)
  refine ⟨?_,fun _ => ⟨h.labels sa.collar sa.lab,sa.collar,fun x hx =>
    (Finset.mem_union.mp hx).elim (sa.near x) (sd.near x)⟩⟩
  rw [h.Zn q f,h.gamma q sa,h.localH q D f,h.exit_change q sa sd]

end FlowLocal

theorem flow_local (w : Window) :
    ∀ᶠ a in table w, Numeric a → a.Valid → a.Cold → ∀ U, a.Thin U →
      ∀ j, (run a U).Input j → (run a U).Spaced j → ∀ p : Period, a.radius j ≤ p.L →
      let r := run a U
      ∀ z ∈ p.domain, ∀ t ∈ Icc (0:ℝ) 1, ∀ C D T : Cloud,
        r.sectorOK j p (C ∪ T ∪ D) → Disjoint (C ∪ T) D → Disjoint C T →
        (∀ x ∈ T, nearRadius a j < sepDist p x.1 z) →
        ∀ f : r.labels j (C ∪ T), ∀ A : Cloud,
          r.coeff j p z t (C ∪ T) D f.val A id = r.coeff j p z t C D f.val A id ∧
          (r.coeff j p z t (C ∪ T) D f.val A id ≠ 0 →
            f.val ∈ r.labels j C ∧
            ∀ x ∈ A ∪ D, sepDist p x.1 z ≤ 2 * K₀ a * a.R j) := by
  filter_upwards [Swap.local_scale w,Swap.fill_size w,FlowLocal.scales w] with a sc fill size
  intro n v cold U _ j _ sp p hp r z _ t _ C D T hx _ _ far f A
  have q : FlowLocal.Data a U j p :=
    ⟨n,v,cold,sc,sp,fill n v U j sp,size.1,
      (mul_le_mul_of_nonneg_right size.2 (Nat.cast_nonneg _)).trans hp⟩
  have ce := Swap.sector_sub hx Finset.subset_union_left
  have c := Swap.sector_sub ce Finset.subset_union_left
  have h : FlowLocal.Pair a j p z (C ∪ T) C := by
    refine ⟨⟨ce.1,fun x m => (ce.2 x m).1⟩,⟨c.1,fun x m => (c.2 x m).1⟩,?_⟩
    intro x near
    have out : x ∉ T := fun m => (far x m).not_ge (FlowLocal.close_dist near)
    simp [out]
  obtain ⟨eq,on'⟩ := h.coeff q (D := D) (fun x m => (hx.2 x (Finset.mem_union_right _ m)).1)
    f.property A t
  exact ⟨eq,fun active => ⟨(on' active).1,fun x m =>
    FlowLocal.close_dist ((on' active).2.2 x m)⟩⟩

end Orient.Evo
