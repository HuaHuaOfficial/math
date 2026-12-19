import ReciprocalSums.Cohomology.CrossMThread

/-! The signed row at one unchanged cut; reversing the index and transporting through the product are done before taking the boundary. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace ReciprocalSums.CrossPrime.Triad
open ReciprocalSums.Selmer (Ω Γ ι Quad)
open ReciprocalSums.TateModule ReciprocalSums.Shear ReciprocalSums.EllipticCurves.TateImage ReciprocalSums.EllipticCurves.Center Filter Finset
open scoped Classical Topology
open ReciprocalSums.DescentCohomology.Braid (Motion)
variable {χ:Quad ℚ} {α β:ℚ} {I:Type} [AddCommGroup I] {e:ℕ}
  {a₀ b₀:Γ ℚ} {b:Γ ℚ→I}

def shiftedPair (α β:ℚ) (b:Γ ℚ→I) (Y:I→Geom α β) (g:Γ ℚ) (j:I):Geom α β:=
  G5.CTSk.act (stable α β) g (Y (j+b g))-Y j

theorem pair_thread (hb:Motion (cutGroup χ) b) (Y:I→Geom α β)
    (hy:∀g∈cutGroup χ,∀j,G5.CTSk.act (stable α β) g ((2:ℕ)^e • Y (j+b g))=(2:ℕ)^e • Y j):
    Thread (cutGroup χ) b e (shiftedPair α β b Y):=by
  refine ⟨fun g hg j=>?_,fun j g=>?_,fun g hg f hf j=>?_⟩
  · change (2:ℕ)^e • (G5.CTSk.actHom (stable α β) g (Y (j+b g))-Y j)=0
    rw [nsmul_sub,←map_nsmul,sub_eq_zero]
    exact hy g hg j
  · filter_upwards [hb.near g,loc_move (Y (j+b g)) g] with h hh hi
    rw [shiftedPair,hh,hi,shiftedPair]
  rw [shiftedPair,shiftedPair,shiftedPair,hb.plus g hg f hf,←add_assoc,G5.CTSk.act_mul]
  change _=G5.CTSk.actHom (stable α β) g (_-_)+_
  rw [map_sub]
  change _=(G5.CTSk.act (stable α β) g _ - G5.CTSk.act (stable α β) g _)+_
  abel

def orient (α β:ℚ) (a₀ b₀:Γ ℚ) (D:I→Geom α β) (j:I):Geom α β:=
  G5.CTSk.act (stable α β) (a₀⁻¹*b₀) (D (-j))

theorem oriented_thread (hb:Motion (cutGroup χ) b) (hs:χ b₀=χ a₀)
    {P D:I→Geom α β} (hd:∀j,(2:ℕ)^e • D j=P j)
    (hp:∀g∈cutGroup χ,∀j,G5.CTSk.act (stable α β) g (P j)=P (j+b g)):
    Thread (cutGroup χ) b e (shiftedPair α β b (orient α β a₀ b₀ D)):=by
  have hz:a₀⁻¹*b₀∈cutGroup χ:=by
    change χ (a₀⁻¹*b₀)=1
    rw [map_mul,map_inv,hs,inv_mul_cancel]
  refine pair_thread hb _ fun g hg j=>?_
  change G5.CTSk.act (stable α β) g ((2:ℕ)^e • G5.CTSk.actHom (stable α β) (a₀⁻¹*b₀) (D (-(j+b g))))=
    (2:ℕ)^e • G5.CTSk.actHom (stable α β) (a₀⁻¹*b₀) (D (-j))
  rw [←map_nsmul,←map_nsmul,hd,hd]
  change G5.CTSk.act (stable α β) g (G5.CTSk.act (stable α β) (a₀⁻¹*b₀) _) = G5.CTSk.act (stable α β) (a₀⁻¹*b₀) _
  rw [hp _ hz,hp _ hz,hp _ hg]
  congr 1
  abel

end ReciprocalSums.CrossPrime.Triad
