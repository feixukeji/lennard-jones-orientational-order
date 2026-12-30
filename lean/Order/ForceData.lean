import Order.ItemOrigin

/-! The forces in one dyadic layer, evaluated at a single site.
Root and site are separate indices. -/
noncomputable section
open LJ Real Finset Filter Topology
open scoped Classical
namespace Orient.Vib.Mod
open Concrete FinVol

def listSites (B : ℝ) (k : ℕ) := insert 0 (offsets (B*2^k))

def roots {M : ℕ} (h : 0 < M) (B : ℝ) (k : ℕ) (j : Sites M) :=
  (listSites B k).image fun v => (translation h v).symm j

def siteForce {M : ℕ} (a : Params) (U : Correction) (x : ℝ) (k : ℕ)
    (d : Plane) (r j : Sites M) (z : Vec (dim M)) :=
  fderiv ℝ (item a U x k r) ((pack M).symm z) (atom j d)

def incidenceCost (B : ℝ) := (4*B+3)^2+1

lemma incidence_pos (B : ℝ) : 0 < incidenceCost B := by unfold incidenceCost; positivity

lemma list_count {B : ℝ} (hb : 0 ≤ B) (k : ℕ) :
    ((listSites B k).card:ℝ) ≤ incidenceCost B*4^k := by
  have n := card_insert_le (0:Lattice) (offsets (B*2^k))
  have b := offsets_count hb (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := k))
  rw [pow_right_comm _ k 2,show (2:ℝ)^2 = 4 by norm_num] at b
  refine (Nat.cast_le.mpr n).trans ?_
  rw [Nat.cast_add,Nat.cast_one,incidenceCost,add_mul,one_mul]
  exact add_le_add b (one_le_pow₀ (by norm_num))

lemma inverse_translations {M : ℕ} (h : 0 < M) (j : Sites M) :
    ∃ p : Sites M → Lattice, (∀ i, translation h (p i) j = i) ∧
      Function.Injective (fun i => (translation h (p i)).symm j) := by
  choose p hp using transitive h j
  refine ⟨p,hp,?_⟩
  intro i k e
  dsimp only at e
  let y := (translation h (p i)).symm j
  have a : translation h (p i) y = j := Equiv.apply_symm_apply _ _
  have b : translation h (p k) y = j := by
    unfold y
    rw [e,Equiv.apply_symm_apply]
  have q : translation h (p i) (translation h (p k) y) =
      translation h (p k) (translation h (p i) y) := by
    simp only [translation,← Crystal.shift,add_comm (p k)]
  rwa [a,b,hp,hp] at q

lemma no_incidence {M : ℕ} (h : 0 < M) {B : ℝ} {k : ℕ} {i j : Sites M}
    (notin : i ∉ roots h B k j) (d : Plane) (v : Lattice) (hv : v ∈ listSites B k) :
    relative i (atom j d) v = 0 := by
  have ne (u : Lattice) (m : u ∈ listSites B k) : translation h u i ≠ j := by
    intro e
    exact notin (mem_image.mpr ⟨u,m,by rw [← e,Equiv.symm_apply_apply]⟩)
  have diff : i ≠ j := by
    intro eq
    apply ne 0 (mem_insert_self ..)
    change (torus h 0).tr 0 i = j
    exact ((torus h 0).zero i).trans eq
  rw [relative,reindex h]
  simp [atom,diff,ne _ hv]

theorem force_table (w : Window) {ρ : ℝ} (hr : 4/63 ≤ ρ) :
    ∀ᶠ a in table w, ∀ U L, Regular a.η L U → PlaneNorm a.η U a.normBudget →
      0 ≤ a.normBudget → ∀ x, Margin a x → ∀ k {M} (i : Sites M) (u v : Field M),
      ∃ d ∈ listSites (listRadius a) k,
        |D₂ (item a U x k i) u v v| ≤ ρ^k*‖relative i v d‖^2 := by
  have hp : 0 < ρ := lt_of_lt_of_le (by norm_num) hr
  apply table_iff.mpr
  refine .of_forall fun _ => ?_
  filter_upwards [self_mem_nhdsWithin] with η he
  intro L _ Ct _ ct _
  filter_upwards [knobs_large (by decide : 3 < 26) 0] with f p
  obtain ⟨A,_,h⟩ := correction_hessian (radius_pos w).le (show 0 < η from he)
    (inv_pos.mpr p) hr
  filter_upwards [eventually_ge_atTop (A*(f 10)⁻¹)] with β hb
  intro y _ U L reg norm hd x m k M i u v
  obtain ⟨d,mem,c⟩ := h m rfl rfl rfl reg norm hd k i u v
  have l : A*(f 10)⁻¹/β ≤ 1 := (div_le_one (show 0 < β from m.beta)).mpr hb
  exact ⟨d,mem,c.trans (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_left (by positivity) l) (sq_nonneg _))⟩

end Orient.Vib.Mod
