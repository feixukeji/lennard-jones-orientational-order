import Order.FlowCut
import Order.FlowFactorDefs
import Order.FlowExponent

noncomputable section
open LJ Set Filter Topology
open scoped Classical
namespace Orient.Evo.Flow
open Thin Swap.Jet

variable {r : Run} {j k : ℕ} {p : Period} {z : Plane} {x : Args k}
  {σ : Fin k → Bits} {l m : List (Op k)} {f u : SectorFn k}
  {P t sign D W : ℝ} {I : Finset (Fin k)} {g : Args k → ℝ}

lemma sliced_product (bn : 1 ≤ r.B₀ j) (rn : 1 ≤ (r.a.R j:ℝ)) (hz : z ∈ p.domain)
    (hi : l.length ≤ 7) (sub : m.Sublist l)
    (hp : 1 ≤ P) (product : productEstimate P) (hw : 0 ≤ W)
    (hd : 0 ≤ D) (sgn : |sign| = 1) (pos : 0 < g x)
    (sg : ∃ s : Set (Args k), IsOpen s ∧ x ∈ s ∧ ContDiffOn ℝ 7 g s)
    (su : ∃ s : Set (Args k), IsOpen s ∧ x ∈ s ∧ SmoothOn 7 s u)
    (eq : ∀ᶠ y in 𝓝 x, ∀ B, f y B = g y * Real.exp (u y B))
    (cost : ∀ b : List (Op k), b.Sublist l → ∀ B, mixed b (fun y _ => g y) x B ≠ 0 →
      (∀ o ∈ b, ¬ outer r j p z x o.1 ∧ o.2 ≠ none) ∧
      ∀ A, |mixed b (fun y _ => g y) x B| * Real.exp (u x A) ≤ W)
    (low : ∀ b : List (Op k), b.Sublist m → 1 ≤ b.length → b.length ≤ 6 → ∀ A,
      |mixed b u x A| ≤ allowance r j p z l.length x b)
    (top : 1 ≤ m.length → sign * mixed m u x Finset.univ ≤
      allowance r j p z l.length x m + D) :
    sign * mixed m f x Finset.univ ≤ P * W * (allowance r j p z l.length x m + D) := by
  by_cases e : m = []
  · subst m
    rw [mixed,eq.self_of_nhds,allowance,ite_eq_left rfl]
    have a : |g x| * Real.exp (u x Finset.univ) ≤ W :=
      (cost [] (by simp) Finset.univ pos.ne').2 _
    refine (sign_le sgn).trans ?_
    rw [abs_mul,abs_of_pos (Real.exp_pos _)]
    exact (a.trans (le_mul_of_one_le_left hw hp)).trans
      (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right hd))
  have mn := List.length_pos_iff.mpr e
  have len := sub.length_le.trans hi
  obtain ⟨V,hv,xv,bv⟩ := sg
  obtain ⟨U,hu,xu,bu⟩ := su
  obtain ⟨T,et,ht,xt⟩ := mem_nhds_iff.mp eq
  let S := V ∩ U ∩ T
  have hs : IsOpen S := (hv.inter hu).inter ht
  have xs : x ∈ S := ⟨⟨xv,xu⟩,xt⟩
  have match' := MixedExp.congr_on (f := f) (g := fun y A => g y * Real.exp (u y A))
    hs (fun _ hy => et hy.2) m xs Finset.univ
  rw [match']
  refine product hs xs m mn len (allowance r j p z l.length x)
    (fun _ _ => allowance_nn bn p z _ x _) ?_ (fun y _ => g y) u
    (fun _ => bv.mono fun _ hy => hy.1.1) (fun B => (bu B).mono fun _ hy => hy.1.2)
    W D sign hw hd sgn pos.le ?_ ?_ (top mn)
  · intro a b c _ _ hc
    exact allowance_glue bn p z x (hc.length_le.trans sub.length_le) hi
  · intro b sb B ne
    obtain ⟨near,h⟩ := cost b (sb.trans sub) B ne
    exact ⟨fun _ => near_allowance bn rn hz (sb.trans sub).length_le hi
      (fun o ho => (near o ho).1),h⟩
  intro b sb lo lt
  exact low b sb lo (by omega)

lemma charge_entry (bn : 1 ≤ r.B₀ j) (rn : 1 ≤ (r.a.R j:ℝ)) (hz : z ∈ p.domain)
    (hx : x ∈ SectorSpace.domain r p k) (hl : legal l)
    (lo : 1 ≤ l.length) (hi : l.length ≤ 7)
    (sm : SmoothOn 7 (SectorSpace.domain r p k) f) (hp : 1 ≤ P) (hw : 0 ≤ W)
    (cost : cutBudget r j p t z x σ l f P W) :
    let G := mixed l f x Finset.univ
    let T := price r j p z (positions x l)
    (l.length ≤ 6 → |G| ≤ (2^7*P) * W * T) ∧
    (l.length = 7 → ∀ S : ℝ, 0 ≤ S → periodOp r p (r.flow j t) 7 S →
      ∀ d : ℝ, |d| = 1 → d * G ≤ (2^7*P) * W * (T + gap r j p t x σ l S d)) := by
  intro G T
  have step {D sign : ℝ} := apply_cuts (D := D) (sign := sign) bn rn hz hx lo hi sm hp hw cost
  constructor
  · intro small
    apply signs
    intro d ds
    have h := step (D := 0) le_rfl ds (fun h => by omega)
    rwa [add_zero] at h
  intro seven S sn hs d ds
  exact step (gap_nonnegative hx hl seven hs ds σ) ds (fun _ => ⟨rfl,S,sn,hs,rfl⟩)

lemma term_smooth (η : 0 < r.a.η) (hx : x ∈ SectorSpace.domain r p k)
    (col : SectorSpace.coloured r j σ) {K : ℝ} (nn : 0 ≤ K)
    (terms : Action.Average.Terms r j p (integrand r j p t) K)
    (i : Index) (a : ChangeSample r j) :
    SmoothOn 7 (SectorSpace.domain r p k) (term r j p t x σ i a) :=
  fun B => (SectorPartials.to_bound (n := 7) (SectorSpace.domain_open r p k) nn
    (fun _ hy => (term_data η hx col nn terms i hy B).2 a)).1

end Orient.Evo.Flow
