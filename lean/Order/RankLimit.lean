import Orient.Thin.Tensor

/-! Mixed divided differences commute with the limit of the priority
discretization. Each independent rank is read only in an enlarged disc. -/
noncomputable section
open LJ Filter Topology Finset
open scoped Classical
namespace Orient.Thin.Cluster

variable {k : ℕ} {x : Args k} {A : Finset (Fin k)} {L : Grid k}
  {ι α κ : Type} {s : Set κ} {F : Family κ α k}

lemma delta_tendsto {f : ℕ → SectorFn k} {g : SectorFn k}
    (h : ∀ z, ‖z-x‖ ≤ radius L → ∀ B, Tendsto (fun n => f n z B) atTop (𝓝 (g z B))) :
    Tendsto (fun n => delta L (f n) x A) atTop (𝓝 (delta L g x A)) := by
  induction L generalizing f g with
  | nil => exact h x (by simp [radius]) A
  | cons q L ih =>
    simp only [delta]
    apply ih
    intro z hz B
    have e : ‖z+shift q-x‖ ≤ radius (q::L) := by
      rw [radius_cons,show z+shift q-x = shift q+(z-x) by abel]
      exact (norm_add_le _ _).trans (by gcongr)
    have a := h z (hz.trans (by rw [radius_cons]; exact le_add_of_nonneg_left (norm_nonneg _)))
    exact ((h _ e B).sub (a (omitAt q B))).div_const _

private lemma delta_upper (q : Step k) (f : SectorFn k) :
    delta L (upper q f) x A = delta L f (x+shift q) A := by
  induction L generalizing f with
  | nil => rfl
  | cons e L ih =>
    rw [delta,delta,← ih]
    congr 1
    funext z B
    simp only [endpoints,upper,add_right_comm z (shift e)]

private lemma delta_lower (q : Step k) (f : SectorFn k) :
    delta L (lower q f) x A = delta L f x (omitAt q A) := by
  induction L generalizing f with
  | nil => rfl
  | cons e L ih =>
    rw [delta,delta,← ih]
    congr 1
    funext z B
    have eq : omitAt q (omitAt e B) = omitAt e (omitAt q B) := by
      unfold omitAt
      split_ifs <;> simp [Finset.erase_right_comm]
    simp only [endpoints,lower,eq]

lemma control_of_subgrids {d : Fin k → ℝ} {b : ℝ}
    (hd : ∀ i, d i ∈ Set.Ioc (0 : ℝ) 1)
    (rd : ∀ z, ‖z-x‖ ≤ radius L → ∀ B, Reads s (fun t => F t z B))
    (le : ∀ l : Grid k, l.Sublist L → ∀ z, ‖z-x‖ + radius l ≤ radius L → ∀ B t,
      |delta l (F t) z B| ≤ b * payment d l) :
    Control s d x A L F b := by
  induction L generalizing F b with
  | nil =>
    refine ⟨rd x (by simp [radius]) A,fun t => ?_⟩
    simpa [delta,payment,touched] using le [] (.slnil) x (by simp) A t
  | cons q L ih =>
    have sub : radius L ≤ radius (q::L) :=
      by rw [radius_cons]; exact le_add_of_nonneg_left (norm_nonneg _)
    have up (z : Args k) (r : ℝ) (h : ‖z-x‖+r ≤ radius L) :
        ‖z+shift q-x‖+r ≤ radius (q::L) := by
      rw [radius_cons,show z+shift q-x = shift q+(z-x) by abel]
      linarith [norm_add_le (shift q) (z-x)]
    have up' (z : Args k) (h : ‖z-x‖ ≤ radius L) : ‖z+shift q-x‖ ≤ radius (q::L) := by
      simpa using up z 0 (by simpa using h)
    rw [Control]
    refine ⟨ih (fun z h B => rd _ (up' z h) B) ?_,
      ih (fun z h B => rd z (h.trans sub) (omitAt q B)) ?_,ih ?_ ?_⟩
    · intro l hl z hz B t
      rw [delta_upper]
      exact le l (hl.cons q) _ (up _ _ hz) B t
    · intro l hl z hz B t
      rw [delta_lower]
      exact le l (hl.cons q) _ (hz.trans sub) _ _
    · intro z h B t u he
      have h₁ : F t (z+shift q) B = F u (z+shift q) B := rd _ (up' z h) B t u he
      have h₂ : F t z (omitAt q B) = F u z (omitAt q B) := rd z (h.trans sub) _ t u he
      simp only [endpoints,h₁,h₂]
    · intro l hl z hz B t
      have e := le (q::l) (hl.cons_cons q) z (by rw [radius_cons,radius_cons]; linarith) B t
      rw [delta,payment_cons,← mul_assoc] at e
      by_cases a : q.1.1 ∈ touched (L.map Prod.fst)
      · have h₀ : 0 ≤ b := by
          simpa [delta,payment,touched] using
            (abs_nonneg _).trans (le [] (List.nil_sublist _) x
              (by simpa [radius] using radius_nonneg (q::L)) B t)
        have lo : charge d q l ≤ 1 := by unfold charge; split; exact le_rfl; exact (hd _).2
        rw [show charge d q L = 1 from ite_eq_left a,mul_one]
        exact e.trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right h₀ lo)
          (prod_nonneg fun _ _ => (hd _).1.le))
      · have a' : q.1.1 ∉ touched (l.map Prod.fst) := by
          simp only [touched,List.mem_toFinset] at a ⊢
          exact fun h => a (((hl.map Prod.fst).map Prod.fst).subset h)
        simpa only [charge,ite_eq_right a,ite_eq_right a'] using e

lemma activity_local {p : Period} {η : ℝ} (w : Window) (β : ℝ)
    (he : 0 < η) (hu : η ≤ 1/4) (y : ι → Plane) (i : ι)
    [LinearOrder α] (z : Args k) (hz : ‖z-x‖ ≤ 1/4) (B : Finset (Fin k)) :
    Reads (support (1/2) p x y i) (activity (α := α) w β η p z B y i) := by
  intro t u e
  apply activity_reads w β he p z B y i t u
  intro a ha
  apply e
  rcases a with j|j
  · change d p (x j) (y i) < 2*(1/2)
    change d p (z j) (y i) < 2*η at ha
    have b := d_bound p (x j) (y i) (z j) (y i)
    rw [sub_sub_sub_cancel_right,norm_sub_rev] at b
    have l : ‖z j-x j‖ ≤ 1/4 := (norm_le_pi_norm (z-x) j).trans hz
    linarith
  · exact ha

end Orient.Thin.Cluster
