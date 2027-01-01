import CoreProof
open RealProof
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

theorem case1 : ∀ x : ℝ, 0 ≤ x^4 - 4 * x + 3 := by
  intro x
  refine restore (s := - x + 1) (q := x^2 + 2 * x + 3) (by ring) ?_
  rcases le_total x (-1) with hl | hl
  have hu : 0 ≤ -1 - x := sub_nonneg.mpr hl
  apply cell (d := 1) (r := 2 + 1 * (-1 - x)^2)
  · norm_num
  · ring
  · positivity
  rcases le_total (1 : ℝ) x with hr | hr
  have hu : 0 ≤ x - 1 := sub_nonneg.mpr hr
  apply cell (d := 1) (r := 6 + 4 * (x - 1)^1 + 1 * (x - 1)^2)
  · norm_num
  · ring
  · positivity
  have hu : 0 ≤ x - (-1) := sub_nonneg.mpr (by assumption)
  have hv : 0 ≤ (1) - x := sub_nonneg.mpr (by assumption)
  apply cell (d := ((2 : ℝ))^2) (r := 2 * ((1) - x)^2 + 4 * (x - (-1))^1 * ((1) - x)^1 + 6 * (x - (-1))^2)
  · norm_num
  · ring
  · positivity
example : (fun x : ℝ => x^4 - 4 * x + 3) (1) = 0 := by norm_num

theorem case2 : ¬ (∀ x : ℝ, 0 ≤ x^2 - 2) := by
  intro h
  have bad := h (0)
  norm_num at bad

theorem case3 : ¬ (∀ x : ℝ, 0 ≤ x^4 - 5 * x^2 + 4) := by
  intro h
  have bad := h (-35184372088831/17592186044416)
  norm_num at bad
example : (fun x : ℝ => x^4 - 5 * x^2 + 4) (-2) = 0 := by norm_num
example : (fun x : ℝ => x^4 - 5 * x^2 + 4) (-1) = 0 := by norm_num
example : (fun x : ℝ => x^4 - 5 * x^2 + 4) (1) = 0 := by norm_num
example : (fun x : ℝ => x^4 - 5 * x^2 + 4) (2) = 0 := by norm_num

theorem case4 : ∀ x : ℝ, 0 ≤ x^4 - 4 * x^2 + 4 := by
  intro x
  refine restore (s := - x^2 + 2) (q := 1) (by ring) ?_
  positivity

theorem case5 : ¬ (∀ x : ℝ, 0 ≤ x^3 - x) := by
  intro h
  have bad := h (-3)
  norm_num at bad
example : (fun x : ℝ => x^3 - x) (-1) = 0 := by norm_num
example : (fun x : ℝ => x^3 - x) (0) = 0 := by norm_num
example : (fun x : ℝ => x^3 - x) (1) = 0 := by norm_num

theorem case6 : ∀ x : ℝ, 0 ≤ x^2 + 1 := by
  intro x
  refine restore (s := 1) (q := x^2 + 1) (by ring) ?_
  positivity

theorem case7 : ∀ x : ℝ, 0 ≤ x^2 - 6 * x + 9 := by
  intro x
  refine restore (s := x - 3) (q := 1) (by ring) ?_
  positivity
example : (fun x : ℝ => x^2 - 6 * x + 9) (3) = 0 := by norm_num

theorem case8 : ∀ x : ℝ, 0 ≤ x^4 + x + 1 := by
  intro x
  refine restore (s := 1) (q := x^4 + x + 1) (by ring) ?_
  rcases le_total x (-1) with hl | hl
  have hu : 0 ≤ -1 - x := sub_nonneg.mpr hl
  apply cell (d := 1) (r := 1 + 3 * (-1 - x)^1 + 6 * (-1 - x)^2 + 4 * (-1 - x)^3 + 1 * (-1 - x)^4)
  · norm_num
  · ring
  · positivity
  rcases le_total (1 : ℝ) x with hr | hr
  have hu : 0 ≤ x - 1 := sub_nonneg.mpr hr
  apply cell (d := 1) (r := 3 + 5 * (x - 1)^1 + 6 * (x - 1)^2 + 4 * (x - 1)^3 + 1 * (x - 1)^4)
  · norm_num
  · ring
  · positivity
  rcases le_total x (0) with hi0 | lo0
  have hu : 0 ≤ x - (-1) := sub_nonneg.mpr (by assumption)
  have hv : 0 ≤ (0) - x := sub_nonneg.mpr (by assumption)
  apply cell (d := ((2 : ℝ))^4) (r := 16 * ((0) - x)^4 + 16 * (x - (-1))^1 * ((0) - x)^3 + 48 * (x - (-1))^2 * ((0) - x)^2 + 48 * (x - (-1))^3 * ((0) - x)^1 + 16 * (x - (-1))^4)
  · norm_num
  · ring
  · positivity
  have hu : 0 ≤ x - (0) := sub_nonneg.mpr (by assumption)
  have hv : 0 ≤ (1) - x := sub_nonneg.mpr (by assumption)
  apply cell (d := ((2 : ℝ))^4) (r := 16 * ((1) - x)^4 + 80 * (x - (0))^1 * ((1) - x)^3 + 144 * (x - (0))^2 * ((1) - x)^2 + 112 * (x - (0))^3 * ((1) - x)^1 + 48 * (x - (0))^4)
  · norm_num
  · ring
  · positivity

theorem case9 : ∀ x : ℝ, 0 ≤ x^6 - 3 * x^2 + 2 := by
  intro x
  refine restore (s := - x^2 + 1) (q := x^2 + 2) (by ring) ?_
  positivity
example : (fun x : ℝ => x^6 - 3 * x^2 + 2) (-1) = 0 := by norm_num
example : (fun x : ℝ => x^6 - 3 * x^2 + 2) (1) = 0 := by norm_num

theorem case10 : ¬ (∀ x : ℝ, 0 ≤ x^2 - 2 * x - 1) := by
  intro h
  have bad := h (0)
  norm_num at bad

theorem case11 : ¬ (∀ x : ℝ, 0 ≤ x^3 - 3 * x + 2) := by
  intro h
  have bad := h (-5)
  norm_num at bad
example : (fun x : ℝ => x^3 - 3 * x + 2) (-2) = 0 := by norm_num
example : (fun x : ℝ => x^3 - 3 * x + 2) (1) = 0 := by norm_num

theorem case12 : ¬ (∀ x : ℝ, 0 ≤ - x^2 + 4) := by
  intro h
  have bad := h (-6)
  norm_num at bad
example : (fun x : ℝ => - x^2 + 4) (-2) = 0 := by norm_num
example : (fun x : ℝ => - x^2 + 4) (2) = 0 := by norm_num

theorem case13 : ¬ (∀ x : ℝ, 0 ≤ x^4 - 1) := by
  intro h
  have bad := h (0)
  norm_num at bad
example : (fun x : ℝ => x^4 - 1) (-1) = 0 := by norm_num
example : (fun x : ℝ => x^4 - 1) (1) = 0 := by norm_num

theorem case14 : ∀ x : ℝ, 0 ≤ x^4 - 2 * x^2 + 1 := by
  intro x
  refine restore (s := - x^2 + 1) (q := 1) (by ring) ?_
  positivity
example : (fun x : ℝ => x^4 - 2 * x^2 + 1) (-1) = 0 := by norm_num
example : (fun x : ℝ => x^4 - 2 * x^2 + 1) (1) = 0 := by norm_num

theorem case15 : ∀ x : ℝ, 0 ≤ x^6 + 1 := by
  intro x
  refine restore (s := 1) (q := x^6 + 1) (by ring) ?_
  positivity

theorem case16 : ∀ x : ℝ, 0 ≤ x^2 + 4 * x + 5 := by
  intro x
  refine restore (s := 1) (q := x^2 + 4 * x + 5) (by ring) ?_
  rcases le_total x (-2) with hl | hl
  have hu : 0 ≤ -2 - x := sub_nonneg.mpr hl
  apply cell (d := 1) (r := 1 + 1 * (-2 - x)^2)
  · norm_num
  · ring
  · positivity
  rcases le_total (2 : ℝ) x with hr | hr
  have hu : 0 ≤ x - 2 := sub_nonneg.mpr hr
  apply cell (d := 1) (r := 17 + 8 * (x - 2)^1 + 1 * (x - 2)^2)
  · norm_num
  · ring
  · positivity
  have hu : 0 ≤ x - (-2) := sub_nonneg.mpr (by assumption)
  have hv : 0 ≤ (2) - x := sub_nonneg.mpr (by assumption)
  apply cell (d := ((4 : ℝ))^2) (r := 1 * ((2) - x)^2 + 2 * (x - (-2))^1 * ((2) - x)^1 + 17 * (x - (-2))^2)
  · norm_num
  · ring
  · positivity

theorem case17 : ∀ x : ℝ, 0 ≤ x^4 - 2 * x + 2 := by
  intro x
  refine restore (s := 1) (q := x^4 - 2 * x + 2) (by ring) ?_
  rcases le_total x (-1) with hl | hl
  have hu : 0 ≤ -1 - x := sub_nonneg.mpr hl
  apply cell (d := 1) (r := 5 + 6 * (-1 - x)^1 + 6 * (-1 - x)^2 + 4 * (-1 - x)^3 + 1 * (-1 - x)^4)
  · norm_num
  · ring
  · positivity
  rcases le_total (1 : ℝ) x with hr | hr
  have hu : 0 ≤ x - 1 := sub_nonneg.mpr hr
  apply cell (d := 1) (r := 1 + 2 * (x - 1)^1 + 6 * (x - 1)^2 + 4 * (x - 1)^3 + 1 * (x - 1)^4)
  · norm_num
  · ring
  · positivity
  have hu : 0 ≤ x - (-1) := sub_nonneg.mpr (by assumption)
  have hv : 0 ≤ (1) - x := sub_nonneg.mpr (by assumption)
  apply cell (d := ((2 : ℝ))^4) (r := 5 * ((1) - x)^4 + 8 * (x - (-1))^1 * ((1) - x)^3 + 18 * (x - (-1))^2 * ((1) - x)^2 + 1 * (x - (-1))^4)
  · norm_num
  · ring
  · positivity

theorem case18 : ¬ (∀ x : ℝ, 0 ≤ x^2 - 7 * x + 12) := by
  intro h
  have bad := h (211106232532993/70368744177664)
  norm_num at bad
example : (fun x : ℝ => x^2 - 7 * x + 12) (3) = 0 := by norm_num
example : (fun x : ℝ => x^2 - 7 * x + 12) (4) = 0 := by norm_num

theorem case19 : ¬ (∀ x : ℝ, 0 ≤ x^5 - 4 * x + 2) := by
  intro h
  have bad := h (1)
  norm_num at bad

theorem case20 : ¬ (∀ x : ℝ, 0 ≤ - 1) := by
  intro h
  have bad := h (0)
  norm_num at bad

theorem case21 : ∀ x : ℝ, 0 ≤ 0 := by
  intro x
  exact le_rfl

theorem case22 : ¬ (∀ x : ℝ, 0 ≤ x^6 - 1) := by
  intro h
  have bad := h (0)
  norm_num at bad
example : (fun x : ℝ => x^6 - 1) (-1) = 0 := by norm_num
example : (fun x : ℝ => x^6 - 1) (1) = 0 := by norm_num

theorem case23 : ∀ x : ℝ, 0 ≤ x^4 + 2 * x^2 + 1 := by
  intro x
  refine restore (s := x^2 + 1) (q := 1) (by ring) ?_
  positivity

theorem case24 : ¬ (∀ x : ℝ, 0 ≤ x^3 - 2) := by
  intro h
  have bad := h (0)
  norm_num at bad

theorem case25 : ∀ x : ℝ, 0 ≤ 4 * x^2 - 4 * x + 1 := by
  intro x
  refine restore (s := 2 * x - 1) (q := 1) (by ring) ?_
  positivity
example : (fun x : ℝ => 4 * x^2 - 4 * x + 1) (1/2) = 0 := by norm_num

#print axioms case1
