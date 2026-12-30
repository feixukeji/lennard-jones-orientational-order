import Order.SeparatedSmooth
import Order.GraphCore
import Order.ListHessian

/-! The correction term for a general separated reference list. The
separation hypothesis concerns the mean positions; the argument of the
extended energy ranges over the whole vector space. -/
noncomputable section
open LJ hiding phi
open Real Finset Filter Topology
namespace Orient.Vib.Pinned.Net
open Concrete

variable {b : Record} {p : Period} {y : b.Space} {l q : ℝ} (G : Net b p y l q)

def item (phys : Bool) (a : Params) (U : Correction) (k : ℕ) (i : G.Sites) (u : b.Space) :=
  extendedList a U (offsets (listRadius a*2^k)) k (G.reference phys i) (G.diff phys u i)

def layer (phys : Bool) (a : Params) (U : Correction) (k : ℕ) (u : b.Space) :=
  ∑ i ∈ G.core (listRadius a) k, G.item phys a U k i u

def lists (phys : Bool) (a : Params) (U : Correction) (n : ℕ) (u : b.Space) :=
  (∑ k ∈ range n, G.layer phys a U k u)/6

theorem item_bound {B η τ : ℝ} (hb : 0 ≤ B) (he : 0 < η) (ht : 0 < τ) :
    ∃ A > 0, ∀ {a : Params} {l L δ q : ℝ} {U : Correction}, Margin a (l/2) →
      a.η = η → a.pairTol = τ → listRadius a = B →
      Regular a.η L U → PlaneNorm a.η U δ → 0 ≤ δ →
      ∀ {b : Record} {p : Period} {y : b.Space} (G : Net b p y l q)
        (phys : Bool) (k : ℕ) (i : G.Sites),
      Apart (l/2) (G.reference phys i) (insert 0 (offsets (B*2^k))) →
      ContDiff ℝ 2 (G.item phys a U k i) ∧ ∀ u v : b.Space,
        ∃ d ∈ insert 0 (offsets (B*2^k)), |Mod.D₂ (G.item phys a U k i) u v v| ≤
          A*δ/a.β*(3/32:ℝ)^k*‖G.diff phys v i d‖^2 := by
  obtain ⟨A,ha,H⟩ := Mod.shielded_supported hb he ht (by norm_num : (4:ℝ)/63 ≤ 3/32)
  refine ⟨A,ha,?_⟩
  intro a l L δ q U m eta tol rad reg norm hd b p y G phys k i sep
  subst B
  let V := offsets (listRadius a*2^k)
  let z := G.reference phys i
  let D := fun w => G.diff phys w i
  have nz : 0 ∉ V := by simp [V,offsets_iff]
  have lin (u v : b.Space) (t : ℝ) : D (u+t • v) = D u+t • D v :=
    funext fun x => G.diff_linear phys u v t i x
  obtain ⟨sm,eq⟩ := Mod.extended_smooth m reg nz sep (G.reference_zero phys i) D
    (fun w => G.diff_zero phys w i) (G.diff_smooth phys i) lin k
  refine ⟨sm.of_le (by norm_num),fun u v => ?_⟩
  obtain ⟨d,mem,big⟩ := (insert 0 V).exists_max_image (fun j => ‖D v j‖) (insert_nonempty _ _)
  refine ⟨d,mem,?_⟩
  unfold item
  rw [eq u v,abs_neg]
  by_cases live : Apart a.η (z+(√a.β)⁻¹ • D u) (insert 0 V)
  · let F := fun t : ℝ => A*δ/a.β*(3/32:ℝ)^k*t^2
    let r := ‖D v d‖
    have c : Continuous F := by unfold F; fun_prop
    apply ge_of_tendsto (c.continuousWithinAt (x := r) (s := Set.Ioi r))
    filter_upwards [self_mem_nhdsWithin] with t ht
    have lt : r < t := ht
    exact H m eta tol rfl reg norm hd k z (D u) (D v) t (G.reference_zero phys i)
      (G.diff_zero phys u i) (G.diff_zero phys v i) ((norm_nonneg _).trans_lt lt)
      (fun j hj => (big j hj).trans lt.le) (fun x hx w hw ne => (sep x hx w hw ne).le) live
  have off := Mod.shield_off_at m sep (x := (0:ℝ)) (q := fun t : ℝ => D u+t • D v)
    (fun j => by simp only [Pi.add_apply,Pi.smul_apply]; fun_prop) (by simpa using live)
  have zero : (fun t : ℝ => shield a V z (D u+t • D v) *
      phi U V k (z+(√a.β)⁻¹ • (D u+t • D v))) =ᶠ[𝓝 0] (fun _ => (0:ℝ)) :=
    off.mono fun _ h => mul_eq_zero_of_left h _
  rw [((Mod.Line.const 0).congr zero).second.deriv,abs_zero]
  have := m.beta
  positivity

end Orient.Vib.Pinned.Net
