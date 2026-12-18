import DotsPairRestriction

/-! CP123. Explicit coinduction of a primary continuous cocycle on
ker χ. Both branches are instances of the same transport identity. -/
noncomputable section
namespace DotsCurve.Center.System
open AstraSelmer Filter AddCommGroup
open scoped Classical Topology

theorem slot_transport {X : Type} [AddCommGroup X] (a b : ℤˣ) (f : X →+ X) (P : X × X) :
    slot a (pairOp b f P) = f (slot (a*b) P) := by
  rcases Int.units_eq_one_or a with rfl|rfl <;>
    rcases Int.units_eq_one_or b with rfl|rfl <;> simp [slot,pairOp]

def rep (s : Γ ℚ) (a : ℤˣ) : Γ ℚ := if a = 1 then 1 else s

variable (D : System) (χ : Quad ℚ) (s : Γ ℚ)
theorem sign_rep (hs : χ s ≠ 1) (a : ℤˣ) : χ (rep s a) = a := by
  rcases Int.units_eq_one_or a with rfl | rfl
  · simp [rep]
  simpa [rep] using (Int.units_eq_one_or (χ s)).resolve_left hs

def shift (a : ℤˣ) (σ : Γ ℚ) := (rep s a)⁻¹ * σ * rep s (a * χ σ)

theorem shift_sign (hs : χ s ≠ 1) (a : ℤˣ) (σ : Γ ℚ) : χ (shift χ s a σ) = 1 := by
  simp only [shift,map_mul,map_inv,sign_rep χ s hs]
  rw [mul_assoc,mul_comm (χ σ),←mul_assoc,inv_mul_cancel_left,
    (show χ σ * χ σ = 1 by rcases Int.units_eq_one_or (χ σ) with h|h <;> simp [h])]

theorem shift_mul (a : ℤˣ) (σ τ : Γ ℚ) :
    shift χ s a (σ*τ) = shift χ s a σ * shift χ s (a * χ σ) τ := by
  unfold shift
  rw [map_mul,←mul_assoc a]
  group

def row (f : D.hcycles χ) (a : ℤˣ) (σ : Γ ℚ) : D.A :=
  D.ρ (rep s a) (f.val (shift χ s a σ))

theorem row_mul (hs : χ s ≠ 1) (f : D.hcycles χ) (a : ℤˣ) (σ τ : Γ ℚ) :
    D.row χ s f a (σ*τ) = D.ρ σ (D.row χ s f (a * χ σ) τ) + D.row χ s f a σ := by
  unfold row
  rw [shift_mul, f.property.2.1 _ _ (shift_sign χ s hs _ _) (shift_sign χ s hs _ _),
    map_add,←D.mul,←D.mul,shift,←mul_assoc,mul_inv_cancel_left]

theorem row_fixed (f : D.hcycles χ) (a : ℤˣ) (σ : Γ ℚ) (h : χ σ = 1) :
    D.row χ s f a σ = D.ρ (rep s a) (f.val ((rep s a)⁻¹ * σ * rep s a)) := by
  rw [row,shift,h,mul_one]

theorem row_stable (f : D.hcycles χ) (a : ℤˣ) :
    ∀ᶠ σ in 𝓝 (1 : Γ ℚ), D.row χ s f a σ = 0 := by
  have hc : Tendsto (fun σ : Γ ℚ => (rep s a)⁻¹ * σ * rep s a) (𝓝 1) (𝓝 1) := by
    have hh : Continuous (fun σ : Γ ℚ => (rep s a)⁻¹ * σ * rep s a) := by fun_prop
    simpa using hh.continuousAt (x:=1) |>.tendsto
  filter_upwards [sign_stable χ, hc.eventually f.property.2.2.1] with σ h h'
  rw [D.row_fixed _ _ _ _ _ h,h',map_zero]

def assembled (f : D.hcycles χ) (σ : Γ ℚ) : D.A × D.A :=
  (D.row χ s f 1 σ, D.row χ s f (-1) σ)

theorem slot_assembled (f : D.hcycles χ) (a : ℤˣ) (σ : Γ ℚ) :
    slot a (D.assembled χ s f σ) = D.row χ s f a σ := by
  rcases Int.units_eq_one_or a with rfl|rfl <;> simp [slot,assembled]

theorem assembled_mul (hs : χ s ≠ 1) (f : D.hcycles χ) (σ τ : Γ ℚ) :
    D.assembled χ s f (σ*τ) =
      pairOp (χ σ) (D.ρ σ) (D.assembled χ s f τ) + D.assembled χ s f σ := by
  have hh (a : ℤˣ) :
      slot a (D.assembled χ s f (σ*τ)) =
      slot a (pairOp (χ σ) (D.ρ σ) (D.assembled χ s f τ) + D.assembled χ s f σ) := by
    rw [map_add,slot_transport,slot_assembled,slot_assembled,slot_assembled,D.row_mul _ _ hs]
  apply Prod.ext
  · simpa [slot] using hh 1
  · simpa [slot] using hh (-1)

end DotsCurve.Center.System
#print axioms DotsCurve.Center.System.shift_sign
#print axioms DotsCurve.Center.System.row_stable
#print axioms DotsCurve.Center.System.assembled_mul
