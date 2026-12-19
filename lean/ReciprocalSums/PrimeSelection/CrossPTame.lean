import ReciprocalSums.SimultaneousPrimes.CrossPacket
import ReciprocalSums.LevelStructures.CrossKSupport
import ReciprocalSums.Descent.Tame

/-! The exact odd support is the same for every realized modular level.
This is equality, not an inclusion from a chosen affine equation. -/
namespace ReciprocalSums.CrossPrime.Triad
open ReciprocalSums.EllipticCurves.Center.Receiver.CM (tame)
set_option autoImplicit false
set_option maxHeartbeats 400000
variable {α β : ℚ} {d n : ℕ}

theorem Series.Supports.tame_eq {W : WeierstrassCurve ℚ}
    (h : Series.Supports W n) (hs : Series.Supports W d) (hn : n≠0) (hd : d≠0) :
    tame n = tame d := by
  ext p
  unfold tame
  rw [Finset.mem_erase,Finset.mem_erase,Nat.mem_primeFactors,
    Nat.mem_primeFactors]
  constructor
  · rintro ⟨ho,hp,hp',-⟩
    letI : Fact p.Prime := ⟨hp⟩
    exact ⟨ho,hp,(hs.2 p ho).mp ((h.2 p ho).mpr hp'),hd⟩
  · rintro ⟨ho,hp,hp',-⟩
    letI : Fact p.Prime := ⟨hp⟩
    exact ⟨ho,hp,(h.2 p ho).mp ((hs.2 p ho).mpr hp'),hn⟩

theorem Packet.tame_eq (P : Packet α β) (hd : d≠0) (hs : Series.Supports (E α β) d) :
    tame (Series.level α β) = tame d := by
  obtain ⟨hb,hba⟩ := P.positive
  exact (Series.supports (hb.trans hba).ne' hb.ne' hba.ne').tame_eq hs
    (zero_lt_one.trans (Series.level_gt α β)).ne' hd

end ReciprocalSums.CrossPrime.Triad
