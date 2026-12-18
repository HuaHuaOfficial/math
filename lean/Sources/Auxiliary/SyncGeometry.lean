import Assembly28
import SyncEnd
namespace CP28Sync

theorem full_locked (geo : CP28.Gap) (h : LockedRemaining) : DotsExact.Full :=
  CP28.full_gap geo (high_locked h)

theorem full_sync (geo : CP28.Gap) (h : CP25.SyncRemaining) : DotsExact.Full :=
  CP28.full_gap geo (high_sync h)

#print axioms full_locked
#print axioms full_sync
#check full_locked
#check full_sync
end CP28Sync
