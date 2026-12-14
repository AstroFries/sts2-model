import Sts2Tests.VanillaTests
import Sts2Tests.ClassRelicTests
import Sts2Tests.SharedRelicWave1ATests
import Sts2Tests.OvergrowthWave2ATests
import Sts2Tests.OvergrowthWave2BTests
import Sts2Tests.HiveWave3B1Tests
import Sts2Tests.HiveWave3B2Tests
import Sts2Tests.Corpus
import Sts2Tests.UnderdocksWave3A1Tests
import Sts2Tests.UnderdocksWave3A2Tests
import Sts2Tests.GloryWave3C1Tests
import Sts2Tests.GloryWave3C2Tests
import Sts2Tests.GloryWave3C2RevivalTests
import Sts2Tests.PowerWave6ATests
import Sts2Tests.PowerWave6BTests
import Sts2Tests.PowerWave6CTests
import Sts2Tests.PowerWave6DTests

namespace Sts2Tests.CombatDomain

def unitTests : List (String × Bool) :=
  Sts2Tests.combatVanillaTests ++ Sts2Tests.ClassRelicTests.allClassRelicTests ++
    Sts2Tests.SharedRelicWave1ATests.allWave1ATests ++
    Sts2Tests.OvergrowthWave2ATests.allOvergrowthWave2ATests ++
    Sts2Tests.OvergrowthWave2BTests.allOvergrowthWave2BTests ++
    Sts2Tests.HiveWave3B1Tests.allHiveWave3B1Tests ++
    Sts2Tests.UnderdocksWave3A1Tests.allUnderdocksWave3A1Tests ++
    Sts2Tests.HiveWave3B2Tests.allHiveWave3B2Tests ++
    Sts2Tests.UnderdocksWave3A2Tests.allUnderdocksWave3A2Tests ++
    Sts2Tests.GloryWave3C1Tests.allGloryWave3C1Tests ++
    Sts2Tests.GloryWave3C2Tests.allGloryWave3C2Tests ++
    Sts2Tests.GloryWave3C2RevivalTests.allGloryRevivalTests ++
    Sts2Tests.PowerWave6ATests.allPowerWave6ATests ++
    Sts2Tests.PowerWave6BTests.allPowerWave6BTests ++
    Sts2Tests.PowerWave6CTests.allPowerWave6CTests ++
    Sts2Tests.PowerWave6DTests.allPowerWave6DTests

def corpus : Sts2Tests.Corpus.CorpusSpec := Sts2Tests.Corpus.combatCorpus

end Sts2Tests.CombatDomain
