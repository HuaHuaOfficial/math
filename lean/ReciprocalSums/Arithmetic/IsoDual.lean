import ReciprocalSums.Arithmetic.IsoForward

/-! The dual is doubling after any lift. Its two-sided composite is
    multiplication by two, and any commuting square yields the dual square. -/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.IsogenyArithmetic
open ReciprocalSums.EllipticCurves
variable {k : Type*} [Field k] [CharZero k] [IsAlgClosed k] [DecidableEq k] {m D : k}
  (hm : m≠0) (hl : m≠1) (hd : D= -1)

def back (Q : ReciprocalSums.SelmerCompanions.Points m D) : Points m :=
  (forward_surjective hm hl hd Q).choose + (forward_surjective hm hl hd Q).choose

theorem back_forward (P : Points m) : back hm hl hd (forward hm hl hd P) = P+P := by
  have h := (forward_surjective hm hl hd (forward hm hl hd P)).choose_spec
  have hp := forward_kernel hm hl hd
    ((forward_surjective hm hl hd (forward hm hl hd P)).choose - P)
    (by rw [map_sub,h,sub_self])
  rw [sub_add_sub_comm,sub_eq_zero] at hp
  exact hp

def reverse : ReciprocalSums.SelmerCompanions.Points m D →+ Points m where
  toFun := back hm hl hd
  map_zero' := by rw [← map_zero (forward hm hl hd),back_forward,zero_add]
  map_add' := by
    intro P Q
    obtain ⟨x,rfl⟩ := forward_surjective hm hl hd P
    obtain ⟨y,rfl⟩ := forward_surjective hm hl hd Q
    rw [← map_add,back_forward,back_forward,back_forward,add_add_add_comm]

theorem reverse_forward (P : Points m) : reverse hm hl hd (forward hm hl hd P)=P+P :=
  back_forward hm hl hd P

theorem forward_reverse (P : ReciprocalSums.SelmerCompanions.Points m D) : forward hm hl hd (reverse hm hl hd P)=P+P := by
  obtain ⟨x,rfl⟩ := forward_surjective hm hl hd P
  rw [reverse_forward,map_add]

theorem reverse_compatible
    {L : Type*} [Field L] [CharZero L] [IsAlgClosed L] [DecidableEq L]
    {n U : L} (hn : n≠0) (ho : n≠1) (hu : U= -1)
    (a : Points m →+ Points n) (b : ReciprocalSums.SelmerCompanions.Points m D →+ ReciprocalSums.SelmerCompanions.Points n U)
    (h : ∀ P, b (forward hm hl hd P)=forward hn ho hu (a P)) (Q : ReciprocalSums.SelmerCompanions.Points m D) :
    a (reverse hm hl hd Q)=reverse hn ho hu (b Q) := by
  obtain ⟨P,rfl⟩ := forward_surjective hm hl hd Q
  rw [h,reverse_forward,reverse_forward,map_add]

end ReciprocalSums.IsogenyArithmetic
