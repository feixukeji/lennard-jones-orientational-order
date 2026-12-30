import Order.VolumeGerm
import Order.VolumeSourceCentre

/-! The active and inactive alternatives for a single marked operation.
The retained set is identified by the deleted labels, even on a face. -/
noncomputable section
open LJ Set Filter Topology MeasureTheory
open scoped Classical
namespace Orient.Evo.Volume.Side
open Concrete Swap.Jet Thin Flow

lemma one_legal {k : ℕ} (o : Op k) : legal [o] := by
  intro i l ne
  exact (ne (Subsingleton.elim (α := Fin 1) i l)).elim

def decomposes (r : Run) (j : ℕ) (p : Period) (t : ℝ) :=
  ∀ z ∈ p.domain, ∀ k (x : Args k) (σ : Fin k → Bits) (o : Op k),
    x ∈ SectorSpace.domain r p k → SectorSpace.coloured r j σ →
    ∀ i : Flow.Index, ∀ q : Sample (r.a.topBit j+1),
    ∀ I F : Finset (Fin k), Finset.univ \ I ⊆ deletions [o] → F ⊆ deletions [o] →
    (∀ m ∈ F, outer r j p z x m) →
    let g := coeffAt r j p t x σ i z (cloud q) I
    let f := cutTerm r j p t x σ i (z,q) I F
    let W := cover r j p t z x σ [o] i (cloud q)
    (g x = 0 ∧ ∀ l : List (Op k), l.length ≤ 1 → mixed l f x Finset.univ = 0) ∨
    ∃ J, sites p σ x (I \ J) = i.1 ∧ regional r j p z x σ I J (cloud q) ∧
      activeBranch o x f g (changeLog r j p t σ I J F (cloud q)) W ∧
      (outer r j p z x o.1 → mixed [o] (fun y _ => g y) x Finset.univ = 0)

theorem split_periods (w : Window) : ∀ᶠ a in table w,
    Numeric a → a.Valid → a.Cold → ∀ U, a.Thin U →
    ∀ j, (run a U).Input j → ∀ p : Period, a.radius j ≤ p.L →
    ∀ t ∈ Icc (0:ℝ) 1, decomposes (run a U) j p t := by
  filter_upwards [flow_factor w,flow_exponent w,flow_norms w,sector_evolution w]
    with a split bound norms evolution
  intro n v c U hu j hi p hp t ht z hz k x σ o hx col i q I F miss sub far g f W
  have h := split n v c U hu j hi p hp z hz t ht k x σ hx col i q [o]
    (one_legal o) (by simp) I F miss sub far
  rcases h with ⟨off,zero⟩|⟨pos,J,del,region,sg,eq,cost⟩
  · exact .inl ⟨off,fun l hl => zero l (by omega) _⟩
  have work := (norms n v c U hu j hi p hp t ht).1
  have sol := (evolution n v c U hu j hi).1
  have sm := (bound n v c U hu j hi sol p hp t ht work z hz k x σ hx I J F (cloud q) region).1
  have nn : 0 ≤ W := cover_nn ..
  refine .inr ⟨J,del,region,⟨pos,sg,sm,eq,?_,?_⟩,?_⟩
  · exact (cost [] (by simp) Finset.univ pos.ne').2
  · intro T
    by_cases off : mixed [o] (fun y _ => g y) x Finset.univ = 0
    · rw [off,abs_zero,zero_mul]
      exact nn
    exact (cost [o] (List.Sublist.refl _) _ off).2 T
  intro outside
  by_contra active
  exact ((cost [o] (List.Sublist.refl _) _ active).1 o (List.mem_singleton.mpr rfl)).1 outside

variable {r : Run} {j k : ℕ} {p : Period} {u : Plane} {t : ℝ}
  {x : Args k} {σ : Fin k → Bits} {o : Op k} {i : Flow.Index}
  {d : Disc} {e : Plane ≃ᵢ Plane} {b : Bool} {q : Sample (r.a.topBit j+1)}

lemma missing (o : Op k) : (Finset.univ : Finset (Fin k)) \ Finset.univ ⊆ deletions [o] := by simp

lemma erased (m : Fin k) :
    (Finset.univ : Finset (Fin k)) \ Finset.univ.erase m ⊆ deletions [(m,none)] := by
  intro l hl
  simpa [deletion_mem] using (show l = m by simpa using hl)

lemma vertex_full (I F : Finset (Fin k)) : vertex I F Finset.univ = I := by
  ext; simp [vertex]

lemma at_full (r : Run) (j : ℕ) (p : Period) (t : ℝ) (x : Args k) (σ : Fin k → Bits)
    (i : Flow.Index) (a : ChangeSample r j) (o : Op k) :
    mixed [o] (cutTerm r j p t x σ i a Finset.univ (deletions [o])) x Finset.univ =
      mixed [o] (Flow.term r j p t x σ i a) x Finset.univ := by
  rcases o with ⟨m,_|l⟩
  · have h : vertex (Finset.univ : Finset (Fin k)) (deletions [(m,none)]) (Finset.univ.erase m) =
        Finset.univ.erase m := by ext; simp [vertex,deletion_mem]
    simp only [mixed,cutTerm,h,vertex_full]
  simp only [mixed,cutTerm,vertex_full]

lemma outside_image (split : decomposes r j p t) (rn : 1 ≤ (r.a.R j:ℝ))
    (hx : x ∈ SectorSpace.domain r p k) (col : SectorSpace.coloured r j σ)
    (i : Flow.Index) (o : Op k)
    (out : q ∉ Samples.confined _ (p.fold '' (e '' Metric.closedBall u (nearRadius r.a j)))) :
    mixed [o] (Flow.term r j p t x σ i (p.wrap (e u),q)) x Finset.univ = 0 := by
  have h := split _ (p.wrap_spec (e u)).1 k x σ o hx col i q
  have off (I) (miss : Finset.univ \ I ⊆ deletions [o]) (l : List (Op k)) (hl : l.length ≤ 1) :
      mixed l (cutTerm r j p t x σ i (p.wrap (e u),q) I ∅) x Finset.univ = 0 := by
    rcases h I ∅ miss (Finset.empty_subset _) (by simp) with a|⟨J,_,region,_⟩
    · exact a.2 _ hl
    apply False.elim
    apply out
    refine (Samples.confined_iff q).mpr fun a ha =>
      Samples.in_image e (region.2.2.2.1 a ha) ((region.2.2.1 a ha).trans_lt ?_)
    have kr := one_le_mul_of_one_le_of_one_le (Swap.K_large r.a) rn
    unfold nearRadius
    linarith
  rcases o with ⟨m,_|l⟩
  · have a := off _ (missing _) [] (by simp)
    have b := off _ (erased m) [] (by simp)
    simp only [mixed,cutTerm,vertex_full] at a b
    simp only [mixed,a,b,sub_self]
  simpa only [mixed,cutTerm,vertex_full] using
    off _ (missing _) [(m,some l)] le_rfl

end Orient.Evo.Volume.Side
