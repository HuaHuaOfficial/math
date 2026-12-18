import DotsKummerChart

/-! Red40. The same chart update on both sides of an old cyclic
isogeny, with no coprimality restriction on the original choice of
lattice periods. In the vertical branch use the full Bezout equation
at the given old level, not a reindexing modulo q on a subdomain. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace DotsCurve.Center.Receiver.CM.Velu
variable {L M : PeriodPair} {w z : ℂ} {n q : ℕ} [hq : Fact q.Prime]

private theorem span_coprime (hn : ¬q∣n) (b : ℤ) :
    ∃ r k : ℤ, (b:ℂ)=(q:ℂ)*r+n*k := by
  have he : (q:ℤ)*Nat.gcdA q n+(n:ℤ)*Nat.gcdB q n=1 :=
    (Nat.gcd_eq_gcd_ab q n).symm.trans
      (by rw [(hq.out.coprime_iff_not_dvd.mpr hn).gcd_eq_one,Nat.cast_one])
  refine ⟨b*Nat.gcdA q n,b*Nat.gcdB q n,?_⟩
  have hb : b=(q:ℤ)*(b*Nat.gcdA q n)+(n:ℤ)*(b*Nat.gcdB q n) := by
    calc
      b = b*1 := (mul_one b).symm
      _ = _ := by rw [←he];ring
  exact_mod_cast hb

/-- The generator w/q gives the new scale w/q and parameter q*z.
In particular the same formula applies with n=1 and n=N. -/
theorem lift_none (hn : ¬q∣n)
    (hL : ∀ t : ℂ, t∈L.lattice ↔ ∃ a b:ℤ, t=w*(a*z+b/(n:ℂ)))
    (h : ∀ x : ℂ, x∈M.lattice ↔ ∃ k:ℤ, x-k*(w/(q:ℂ))∈L.lattice) :
    ∀ t : ℂ, t∈M.lattice ↔ ∃ a b:ℤ, t=(w/q)*(a*((q:ℂ)*z)+b/(n:ℂ)) := by
  have hn' : (n:ℂ)≠0 := Nat.cast_ne_zero.mpr (fun e => hn (e.symm ▸ dvd_zero q))
  have hq' : (q:ℂ)≠0 := Nat.cast_ne_zero.mpr hq.out.ne_zero
  intro t
  rw [h]
  constructor
  · rintro ⟨k,hk⟩
    obtain ⟨a,b,he⟩ := (hL _).mp hk
    refine ⟨a,(q:ℤ)*b+(n:ℤ)*k,?_⟩
    rw [sub_eq_iff_eq_add.mp he]
    push_cast
    field_simp <;> ring
  · rintro ⟨a,b,ht⟩
    obtain ⟨r,k,he⟩ := span_coprime hn b
    refine ⟨k,(hL _).mpr ⟨a,r,?_⟩⟩
    rw [ht,he]
    field_simp <;> ring

/-- The generator w*(z+i)/q keeps w and changes z to (z+i)/q.
This preserves the actual old step w/n, not merely its class mod w. -/
theorem lift_some (hn : ¬q∣n)
    (hL : ∀ t : ℂ, t∈L.lattice ↔ ∃ a b:ℤ, t=w*(a*z+b/(n:ℂ)))
    (i : Fin q)
    (h : ∀ x : ℂ, x∈M.lattice ↔ ∃ k:ℤ, x-k*(w*(z+(i.val:ℂ))/q)∈L.lattice) :
    ∀ t : ℂ, t∈M.lattice ↔ ∃ a b:ℤ, t=w*(a*((z+(i.val:ℂ))/q)+b/(n:ℂ)) := by
  have hn' : (n:ℂ)≠0 := Nat.cast_ne_zero.mpr (fun e => hn (e.symm ▸ dvd_zero q))
  have hq' : (q:ℂ)≠0 := Nat.cast_ne_zero.mpr hq.out.ne_zero
  intro t
  rw [h]
  constructor
  · rintro ⟨k,hk⟩
    obtain ⟨a,b,he⟩ := (hL _).mp hk
    refine ⟨a*q+k,b-a*i.val*n,?_⟩
    rw [sub_eq_iff_eq_add.mp he]
    push_cast
    field_simp <;> ring
  · rintro ⟨a,b,ht⟩
    refine ⟨a,(hL _).mpr ⟨0,b,?_⟩⟩
    rw [ht,Int.cast_zero,zero_mul,zero_add]
    field_simp <;> ring

end DotsCurve.Center.Receiver.CM.Velu
#print axioms DotsCurve.Center.Receiver.CM.Velu.lift_none
#print axioms DotsCurve.Center.Receiver.CM.Velu.lift_some
