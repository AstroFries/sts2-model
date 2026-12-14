import Sts2Model.Run.MapFinalization
import Sts2Model.Content.Encounters.Overgrowth
import Sts2Model.Content.Encounters.Underdocks
import Sts2Model.Content.Encounters.Hive
import Sts2Model.Content.Encounters.Glory

namespace Sts2Model.Content

open Sts2Model.Core Sts2Model.Run

/-- GetMapPointTypes, in the same four act classes as the encounter rosters.
    All indices here are zero-based. -/
def standardMapSpec (id : String) (index : Nat) : Except String StandardMapSpec := do
  let (act,rests,fewer) ←
    if id == overgrowthActSpec.actId then pure (overgrowthActSpec, RestQuota.gaussian 7, false)
    else if id == underdocksActSpec.actId then pure (underdocksActSpec, .gaussian 7, false)
    else if id == hiveActSpec.actId then pure (hiveActSpec, .gaussian 6, true)
    else if id == gloryActSpec.actId then pure (gloryActSpec, .uniform, true)
    else throw s!"unknown map act: {id}"
  unless act.actIndex == index do throw s!"wrong map act index for {id}"
  return ⟨act.baseNumberOfRooms,rests,fewer⟩

end Sts2Model.Content
